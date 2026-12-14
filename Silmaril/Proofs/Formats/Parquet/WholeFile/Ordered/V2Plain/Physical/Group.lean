module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical.Chunk
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical

open Silmaril.Relational Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical
open RecursiveSchema

variable {limits : Int32ByteArrayGroup.Limits} {snapshot : Snapshot.Checked}
  {width group column : Nat} {caps : Tree.Physical.Limits} {g : Footer.RowGroup}
  {leaf : Tree.LeafPlan Tree.Physical.Kind}

private theorem suffixBound {source : Bytes} {layout : FlatColumn.Layout} {frames : List Page.Frame}
    {pages : List (List (Option Bytes))}
    (wire : List.Forall₂ (fun f xs => PageSlots limits source f (.byteArray layout) xs) frames pages) :
    ∀ xs ∈ pages, (Int32ByteArrayGroup.V2Plain.ByteArray.slotWire xs).length ≤ limits.column.maxPageBytes := by
  induction wire with
  | nil => simp
  | cons w _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_, ih⟩
    obtain ⟨_, _, _, _, _, _, size, _, _, _, _, _, split, _⟩ := w.1.1
    rw [← Bytes.length_toList, split, List.length_append] at size
    exact (Nat.le_add_left _ _).trans (size.le.trans w.2.1.2.2.1)

private theorem readCarrier (carrier : Tree.Physical.Carrier snapshot width group column leaf)
    {field : String × WholeFile.Kind} {pages : List (List (Option (WholeFile.Value field.2)))}
    {c : Footer.ColumnChunk} {span : Footer.Span} {frames : List Page.Frame}
    (matching : Matches leaf field) (bounds : ColumnBounds limits caps snapshot g column)
    (groupAt : snapshot.groupAt group = some g) (columnAt : g.columns[column]? = some c)
    (count : c.metadata.numValues = g.numRows) (codec : c.metadata.codec = 0)
    (extent : Page.columnSpan snapshot.footer.start c.metadata = some span)
    (framed : Page.HeaderWire.ChunkFrames limits.column.framing snapshot.bytes span frames)
    (wire : List.Forall₂ (fun f xs => PageSlots limits snapshot.bytes f field.2 xs) frames pages)
    (len : pages.flatten.length = g.numRows.toNat) :
    ∃ out, carrier.read caps = .ok out ∧
      Tree.Physical.Rows.originalAtoms carrier out = pages.flatten.map (atom field.2.layout (payload field.2)) := by
  obtain ⟨plain, cap⟩ := bounds.chunk c span frames columnAt extent framed
  rw [bounds.framing] at framed
  obtain ⟨name, k⟩ := field
  obtain ⟨_, flat, physical, nullable⟩ := matching
  cases carrier with
  | byteArray typed orig =>
    cases k with
    | int32 => simp [typed, kind] at physical
    | byteArray layout =>
      cases Option.some.inj (orig.groupAt.symm.trans groupAt)
      cases Option.some.inj (orig.columnAt.symm.trans columnAt)
      cases Option.some.inj (orig.originalSpan.symm.trans extent)
      have levels : (Tree.Physical.binaryPlan leaf).maxRepetition = 0 ∧
          (Tree.Physical.binaryPlan leaf).maxDefinition = layout.levels.maxDefinition := by
        cases layout <;> simp [Tree.Physical.binaryPlan, Repeated.PlainLeaf.Plan.maxRepetition,
          Repeated.PlainLeaf.Plan.wrappers, Repeated.PlainLeaf.Plan.maxDefinition, Tree.LeafPath.steps,
          Tree.ancestryContext, flat, Repeated.Context.enter, nullable, WholeFile.Kind.layout,
          FlatColumn.Layout.levels, Repeated.Step.wrapper?]
      obtain ⟨out, read, _, _, atoms⟩ := binaryChunk orig levels.1 levels.2 count framed wire cap
        (fun xs hx => (suffixBound wire xs hx).trans bounds.suffix) bounds.values len
      refine ⟨out, ?_, atoms⟩
      simp only [Tree.Physical.Carrier.read, read, Except.mapError]
  | @mixed mix typed orig =>
    cases k with
    | byteArray => simp [typed, kind] at physical
    | int32 layout =>
      change List (List (Option Int32)) at pages
      have signed : mix = .signed .int32 := Tree.Physical.Kind.mixed.inj (typed.symm.trans physical)
      subst mix
      cases orig with
      | boolean h => cases h
      | @signed word tag orig exact =>
        have eq : word = .int32 := Tree.Mixed.Kind.signed.inj tag.symm
        subst word
        cases Option.some.inj (orig.groupAt.symm.trans groupAt)
        cases Option.some.inj (orig.columnAt.symm.trans columnAt)
        cases Option.some.inj (orig.originalSpan.symm.trans extent)
        have shape : orig.plan = .signed leaf.path.site .int32 := by
          simp [orig.projected, exact, Tree.LeafPath.shape, Tree.Mixed.signedPlan, Tree.Physical.mixedPlan, flat]
        have defn : orig.plan.definitions = layout.levels.maxDefinition := by
          cases layout <;> simp [shape, ListPath.Shape.definitions, nullable, WholeFile.Kind.layout, FlatColumn.Layout.levels]
        obtain ⟨out, read, _, slots⟩ := signedChunk orig (by rw [shape]; rfl) (by rw [shape]; rfl)
          defn codec plain count framed wire cap len
        refine ⟨out, ?_, ?_⟩
        · simp only [Tree.Physical.Carrier.read, Tree.Mixed.Carrier.read, read, Except.mapError]
        · have atoms : out.atoms = pages.flatten.map (atom layout RecursiveSchema.Chunk.Word.int32) := by
            simp only [ListPath.Chunk.Observation.atoms, List.flatMap, slots, List.map_flatten]
          simp only [Tree.Physical.Rows.originalAtoms, Tree.Mixed.Rows.originalAtoms, atoms, List.map_map]
          apply List.map_congr_left
          intro x _
          cases x <;> rfl

variable {s : Scan.Schema String WholeFile.Kind} {cols : Scan.Columns s WholeFile.Value}

public theorem read_column (i : Fin s.width) (carrier : Tree.Physical.Carrier snapshot width group column leaf)
    (ordinal : column = i.val) (matching : Matches leaf (s.kind i))
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ColumnBounds limits caps snapshot g column) :
    ∃ out, carrier.read caps = .ok out ∧ Tree.Physical.Rows.originalAtoms carrier out =
      (cols.values i).map (atom (s.kind i).2.layout (payload (s.kind i).2)) := by
  obtain ⟨c, span, fs, ps, atCol, count, codec, extent, framed, pages, slots⟩ := wire.2 i
  rw [slots]
  apply readCarrier carrier matching bounds groupAt (ordinal ▸ atCol) count codec extent framed pages
  rw [← slots, cols.length_eq, wire.1]

open Tree.Physical.Rows.Events.ToIpc (ipcValue)

private theorem ipc_slot (k : WholeFile.Kind) (x : Option (WholeFile.Value k)) :
    (atom k.layout (payload k) x).word.map (fun v => ipcValue (.leaf v)) = x.map (Binary.value k) := by
  cases k <;> cases x <;> rfl

public theorem project_group {sl : Snapshot.Limits} {compiled : Tree.Physical.Compiled sl snapshot}
    (result : Tree.Physical.Rows.Checked compiled caps group) (q : Scan.Projection s)
    (width : compiled.leaves.size = s.width)
    (matching : ∀ i : Fin s.width, ∀ leaf, compiled.leaves[i.val]? = some leaf → Matches leaf (s.kind i))
    (groupAt : snapshot.groupAt group = some g)
    (wire : Group limits snapshot.bytes snapshot.footer.start s g cols)
    (bounds : ∀ i : Fin s.width, ColumnBounds limits caps snapshot g i.val) :
    result.observation.rowCount = (Binary.batch q cols).rowCount ∧
      ∃ columns, Tree.Rows.Projection.traceFor Tree.Physical.Rows.cells (Tree.Physical.Rows.schemaWidths compiled)
        s.width sl.maxSchemaDepth compiled.schema.fields result.observation.rows = some columns ∧
        ∀ j : Fin q.width, ∃ atoms, columns[(q.index j).val]? = some atoms ∧
          atoms = (cols.values (q.index j)).map (atom (s.kind (q.index j)).2.layout (payload (s.kind (q.index j)).2)) ∧
          atoms.map (fun a => some (a.word.map fun v => ipcValue (.leaf v))) =
            (Binary.batch q cols).rows.map (·[j.val]?) := by
  have len : result.input.leaves.length = s.width := by simpa [width] using congrArg List.length result.order
  have count : result.input.admission.value = g := Option.some.inj (result.input.admission.original.symm.trans groupAt)
  refine ⟨by simp [Binary.batch, result.count, count, wire.1], _, len ▸ Tree.Physical.Rows.project_exact result, ?_⟩
  intro j
  let i := q.index j
  have h : i.val < result.input.leaves.length := len.symm ▸ i.isLt
  let l := result.input.leaves[i.val]
  have ordinal : l.column = i.val := by
    have index := congrArg (fun xs : List Nat => xs[i.val]?) result.order
    simpa [List.getElem?_map, List.getElem?_eq_getElem h, width, l] using index
  have selected : compiled.leaves[i.val]? = some l.bound.leaf := by
    simpa only [ordinal] using l.bound.selected
  obtain ⟨out, read, eq⟩ := read_column i l.bound.carrier ordinal (matching i _ selected) groupAt wire
    (ordinal ▸ bounds i)
  cases Except.ok.inj (l.original.symm.trans read)
  refine ⟨Tree.Physical.Rows.originalAtoms l.bound.carrier l.observation, ?_, eq, ?_⟩
  · simp [i, l, len]
  · rw [eq, Binary.batch_column, List.map_map]
    exact List.map_congr_left fun x _ => congrArg some (ipc_slot _ x)

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Physical
