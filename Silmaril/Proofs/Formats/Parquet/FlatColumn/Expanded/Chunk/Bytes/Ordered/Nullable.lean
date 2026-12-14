module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Defs
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Codec.Thms
import Silmaril.Semantics.Relational.Table.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn
open Silmaril.Formats.Parquet.FlatColumn.Expanded
open OrderedInt32
open Silmaril.Relational (AlignedColumns)

variable {snapshot : Snapshot.Checked} {names : List String} {framing : Page.Limits}
  {leaves other : Leaves snapshot names} {g g' : Footer.RowGroup}
  {codecs codecs' : Fin names.length → RequiredChunk.ChunkCodec}
  {values values' : Fin names.length → List (Option Int32)} {rows rs : List (Row names.length)}

theorem schema_order (ls : Leaves snapshot names) :
    snapshot.metadata.schema.tail.map (·.name) = names := by
  obtain ⟨root, fields, schema, _, width⟩ := ls.schema
  rw [schema, List.tail_cons]
  apply List.ext_getElem
  · simpa using width
  · intro j _ hj
    let i : Fin names.length := ⟨j, hj⟩
    have pos := (ls.binding i).leafAt
    rw [ls.ordinal, schema] at pos
    have atField : fields[j]? = some (ls.binding i).leaf := pos
    rw [List.getElem?_eq_getElem (width.symm ▸ hj)] at atField
    rw [List.getElem_map, Option.some.inj atField]
    exact (ls.binding i).leafName

theorem layouts_eq (a b : Leaves snapshot names) : a.layout = b.layout := by
  funext i
  have left := (a.binding i).leafAt
  have right := (b.binding i).leafAt
  rw [a.ordinal] at left
  rw [b.ordinal] at right
  have leaf := Option.some.inj (left.symm.trans right)
  have rep := (a.binding i).leafRepetition
  rw [leaf, (b.binding i).leafRepetition] at rep
  cases ha : a.layout i <;> cases hb : b.layout i <;> simp [ha, hb, Layout.repetition] at rep ⊢

variable {name : String} {layout layout' : Layout}
  {b : Binding snapshot ⟨name, .int32, layout⟩} {b' : Binding snapshot ⟨name, .int32, layout'⟩}
  {c : Footer.ColumnChunk} {s t : Footer.Span} {codec codec' : RequiredChunk.ChunkCodec}
  {xs ys : List (Option Int32)}

theorem column_facts (h : Column framing g c s codec xs layout b) :
    Page.columnSpan snapshot.footer.start c.metadata = some s ∧
    PlainInt32Metadata codec.id name g c ∧ xs.length = g.numRows.toNat ∧
    (layout = .required → ∃ vs : List Int32, xs = vs.map some) := by
  cases layout
  · obtain ⟨vs, rfl, k⟩ := h
    exact ⟨k.1, by simpa only [b.leafName] using k.2.2, by rw [List.length_map, k.length], fun _ => ⟨vs, rfl⟩⟩
  · exact ⟨h.1, by simpa only [b.leafName] using h.2.2, OptionalChunk.CodecChunk.length h, by simp⟩

private theorem column_unique (h : Column framing g c s codec xs layout b)
    (k : Column framing g c t codec' ys layout' b') (eq : layout = layout') :
    codec = codec' ∧ xs = ys := by
  cases eq
  cases layout
  · obtain ⟨_, rfl, left⟩ := h
    obtain ⟨_, rfl, right⟩ := k
    exact ⟨RequiredChunk.ChunkCodec.id_injective (left.pinned.symm.trans right.pinned),
      by rw [left.unique right]⟩
  · exact ⟨RequiredChunk.ChunkCodec.id_injective
      ((OptionalChunk.CodecChunk.pinned h).symm.trans (OptionalChunk.CodecChunk.pinned k)),
      OptionalChunk.CodecChunk.unique h k⟩

theorem unique (h : Chunks framing leaves g codecs values)
    (k : Chunks framing other g' codecs' values') : codecs = codecs' ∧ values = values' := by
  cases Option.some.inj (h.groupAt.symm.trans k.groupAt)
  obtain ⟨_, _, left⟩ := h.columns
  obtain ⟨_, _, right⟩ := k.columns
  have eq (i : Fin names.length) : codecs i = codecs' i ∧ values i = values' i := by
    obtain ⟨_, a, hx⟩ := left i
    obtain ⟨_, b, hy⟩ := right i
    cases Option.some.inj (a.symm.trans b)
    exact column_unique hx hy (congrFun (layouts_eq leaves other) i)
  exact ⟨funext fun i => (eq i).1, funext fun i => (eq i).2⟩

private abbrev Columns (n : Nat) :=
  AlignedColumns (fun _ : Fin n => ()) (fun _ => Option Int32)

theorem rows_unique (h : Rows framing snapshot names rows) (k : Rows framing snapshot names rs) :
    rows = rs := by
  obtain ⟨ls, _, _, a⟩ := h
  obtain ⟨_, _, _, b⟩ := k
  let c : Columns names.length := .ofRows rows
  let d : Columns names.length := .ofRows rs
  have eq : c.values = d.values := (unique a b).2
  have same : c = d := AlignedColumns.ext (by rw [← c.length_eq ⟨0, ls.nonempty⟩, eq, d.length_eq]) eq
  simpa [c, d] using congrArg AlignedColumns.toRows same

theorem assemble (h : Chunks framing leaves g codecs values)
    (length : ∀ i, (values i).length = g.numRows.toNat) : ∃! rs, Rows framing snapshot names rs := by
  let c : Columns names.length := ⟨g.numRows.toNat, values, length⟩
  have ok : Rows framing snapshot names c.toRows := by
    refine ⟨leaves, g, codecs, ?_⟩
    change Chunks _ _ _ _ (AlignedColumns.ofRows c.toRows).values
    rw [AlignedColumns.ofRows_toRows]
    exact h
  exact ⟨_, ok, fun _ k => rows_unique k ok⟩

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable
