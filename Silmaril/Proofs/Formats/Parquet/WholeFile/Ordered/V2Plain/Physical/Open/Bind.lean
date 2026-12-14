module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Batch.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Thms
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.Tree.ListPath.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.ListPath.Chunk.Defs
import all Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open
open RecursiveSchema

variable {snapshot : Snapshot.Checked} {width group column : Nat}
  {g : Footer.RowGroup} {c : Footer.ColumnChunk} {span : Footer.Span}

private theorem binary {plan : Repeated.PlainLeaf.Plan}
    (groupAt : snapshot.groupAt group = some g) (columnAt : g.columns[column]? = some c)
    (path : c.metadata.pathInSchema = plan.site.location.path) (ty : c.metadata.physicalType = .byteArray)
    (plain : PlainChunk c) (codec : c.metadata.codec = 0) (counts : 0 ≤ c.metadata.numValues ∧ 0 ≤ g.numRows)
    (extent : Page.columnSpan snapshot.footer.start c.metadata = some span) :
    ∃ carrier, RecursiveSchema.ByteArray.bindFor snapshot plan group column = .ok carrier := by
  unfold RecursiveSchema.ByteArray.bindFor Repeated.PlainLeaf.Chunk.bindFor
  split
  · simp_all
  · rename_i actual found
    cases Option.some.inj (groupAt.symm.trans found)
    split
    · simp_all
    · rename_i chunk atCol
      cases Option.some.inj (columnAt.symm.trans atCol)
      simp only [Repeated.PlainLeaf.Chunk.require, path, ty, codec, plain.encodings, plain.dictionary,
        plain.index, plain.unindexed, counts.1, counts.2, and_self, ↓reduceDIte, bind, Except.bind]
      split
      · simp_all
      · exact ⟨_, rfl⟩

private theorem lookup {α : Type} {o : Option α} {x : α} (h : o = some x) (e : Tree.LeafError) :
    Tree.lookup o e = .ok ⟨x, h⟩ := by cases h; rfl

public theorem plain_no_dictionary (plain : PlainChunk c) : 8 ∉ c.metadata.encodings := by
  intro eight
  have := List.all_eq_true.mp plain.encodings.2 8 eight
  contradiction

private theorem signed {leaf : Tree.LeafPlan}
    (groupAt : snapshot.groupAt group = some g) (columns : g.columns.length = width)
    (columnAt : g.columns[column]? = some c)
    (path : c.metadata.pathInSchema = leaf.path.site.location.path)
    (ty : c.metadata.physicalType = leaf.path.kind.physical)
    (plain : PlainChunk c) (codec : c.metadata.codec = 0) (counts : 0 ≤ c.metadata.numValues ∧ 0 ≤ g.numRows)
    (extent : Page.columnSpan snapshot.footer.start c.metadata = some span) :
    ∃ carrier, Tree.bindSigned snapshot width group column leaf = .ok carrier := by
  have identity : ListPath.Chunk.Codec.ofId c.metadata.codec = some .uncompressed := by rw [codec]; rfl
  have noDict : ¬Repeated.Chunk.DictionaryEncodings c.metadata := fun h => plain_no_dictionary plain h.2.1
  simp only [Tree.bindSigned, lookup groupAt, Tree.guard, columns, lookup columnAt, path, ty, and_self,
    lookup identity, ListPath.Chunk.bindEncoding, noDict, ListPath.Chunk.checked, plain.encodings,
    plain.dictionary, plain.index, plain.unindexed, counts.1, counts.2, lookup extent, ↓reduceDIte,
    bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

variable {limits : Int32ByteArrayGroup.Limits} {file : File limits}
  {opened : Tree.Physical.Source limits.snapshot file.bytes}

public theorem group_width (file : File limits) (mem : g ∈ file.metadata.rowGroups) :
    g.columns.length = file.schema.width := by
  have assoc := (file.validated.groups g mem).2.2.1
  simpa [file.leaves] using congrArg List.length assoc

public theorem bindLeaf_complete (flat : opened.schema.schema.fields = Physical.Batch.fields file.schema)
    (atGroup : file.metadata.rowGroups[group]? = some g) (i : Fin file.schema.width)
    (plain : ∀ c, g.columns[i.val]? = some c → PlainChunk c) :
    ∃ bound, Tree.Physical.bindLeaf opened.schema group i.val = .ok bound ∧
      Physical.Matches bound.leaf (file.schema.kind i) := by
  obtain ⟨hg, eq⟩ := List.getElem?_eq_some_iff.mp atGroup
  have mem : g ∈ file.metadata.rowGroups := eq ▸ List.getElem_mem hg
  obtain ⟨_, footer, _, lookup⟩ := Physical.Batch.snapshot_exact (file := file) opened
  have groupAt := (lookup group).trans atGroup
  obtain ⟨width, matchLeaf, _⟩ := Physical.Batch.flat_layout flat
  have columns := (group_width file mem).trans width.symm
  have wire := file.ordered.get hg (file.ordered.length_eq ▸ hg)
  simp only [List.get_eq_getElem, eq] at wire
  obtain ⟨c, span, _, _, columnAt, count, codec, extent, _⟩ := wire.2 i
  rw [← footer] at extent
  obtain ⟨path, ty, _⟩ := file.associated mem i columnAt
  have counts : 0 ≤ c.metadata.numValues ∧ 0 ≤ g.numRows := by
    rw [count]
    exact ⟨(file.validated.groups g mem).1, (file.validated.groups g mem).1⟩
  have policy := plain c columnAt
  have index : i.val < opened.schema.leaves.size := width.symm ▸ i.isLt
  unfold Tree.Physical.bindLeaf
  split
  · rename_i absent
    simp [Array.getElem?_eq_getElem index] at absent
  · rename_i leaf found
    have matchesLeaf := matchLeaf i leaf found
    have address := path.trans matchesLeaf.path.symm
    have typed := matchesLeaf.physical
    split
    · rename_i k isMixed
      cases h : (file.schema.kind i).2 <;> simp [isMixed, h, Physical.kind] at typed
      subst k
      let plan := Tree.Mixed.signedPlan (Tree.Physical.mixedPlan leaf (.signed .int32)) .int32
      have physical : c.metadata.physicalType = plan.path.kind.physical := by
        rw [ty, h]; rfl
      obtain ⟨⟨carrier, selected⟩, read⟩ := signed (leaf := plan) groupAt columns columnAt address
        physical policy codec counts extent
      dsimp only [plan, Tree.Physical.mixedPlan] at read
      simp only [Tree.Mixed.bindCarrier, Tree.Physical.mixedPlan, read, Except.mapError,
        bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl, matchesLeaf⟩
    · rename_i isBytes
      cases h : (file.schema.kind i).2 <;> simp [isBytes, h, Physical.kind] at typed
      obtain ⟨carrier, read⟩ := binary (plan := Tree.Physical.binaryPlan leaf) groupAt columnAt address
        (by rw [ty, h]; rfl) policy codec counts extent
      simp only [read, Except.mapError, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl, matchesLeaf⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Open
