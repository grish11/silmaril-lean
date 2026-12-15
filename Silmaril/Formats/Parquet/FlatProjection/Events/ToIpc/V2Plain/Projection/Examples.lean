module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.Defs
import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Projection.Wire.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Examples
import Silmaril.Formats.Parquet.Snapshot.Footer.Examples
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Examples
import all Silmaril.Formats.Parquet.FlatProjection.Defs

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

open FlatProjection.Events (Int32Projection)

def zy : FlatProjection.Events.Checked :=
  ⟨snapshot, 2, Fin.cases (.int32 "z" .optional (leaves.binding ⟨2, by decide⟩))
    (Fin.cases (.int32 "y" .optional (leaves.binding ⟨0, by decide⟩)) Fin.elim0)⟩

private def index (i : Fin zy.width) : Fin names.length :=
  if i.val = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩

/-- Restrict the original three-leaf byte witnesses to the two requested ordinals. -/
def zyProjection : Int32Projection zy {} where
  name i := names[(index i).val]
  layout i := leaves.layout (index i)
  binding i := leaves.binding (index i)
  selected i := by
    rcases i with ⟨_ | _ | k, h⟩ <;> try rfl
    change k + 2 < 2 at h
    omega
  slots i _ := expected.map (· (index i))
  witness i j := by
    have first : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
    subst j
    obtain ⟨spans, _, cols⟩ := chunks.columns
    obtain ⟨c, pos, col⟩ := cols (index i)
    have raw : codecs (index i) = .uncompressed := by
      unfold index
      split <;> rfl
    rw [raw] at col
    exact ⟨c, spans (index i), by rw [leaves.ordinal]; exact pos, col⟩

private theorem flat : FlatProjection.Events.FlatSchema snapshot.metadata.schema :=
  FlatProjection.Events.FlatSchema.of_leaves leaves (by decide +kernel)

private theorem fileFits : FlatProjection.Events.OpenFits {} zy #[2, 0] where
  bytes := by decide +kernel
  fields := by decide
  rows := by decide
  groups := by decide
  width := rfl
  order := by decide +kernel

private theorem opened : FlatProjection.Events.openFile {} source #[2, 0] = .ok zy :=
  FlatProjection.Events.openFile_int32_complete checked flat fileFits
    (fun i => ⟨_, _, _, zyProjection.selected i⟩)

/-- Lowering the field limit to one rejects this two-position request. -/
theorem zyFieldLimit :
    FlatProjection.Events.openFile { primitive := { maxFields := 1 } } source #[2, 0] =
      .error (.fieldLimit 1 2) := by
  unfold FlatProjection.Events.openFile
  dsimp only
  have fits : ¬ ({} : FlatProjection.Events.Limits).primitive.column.maxFileBytes < source.length :=
    Nat.not_lt.mpr fileFits.bytes
  rw [ite_eq_right fits]
  rfl

private theorem optionalFits (name : String) (start : Nat)
    (frame : Page.HeaderWire.ChunkFrames {} source ⟨start, start + 27⟩ [optionalFrame start]) :
    Int32ByteArrayGroup.V2Plain.ColumnFits {} source group (column name start) ⟨start, start + 27⟩ := by
  have size : (27 : Int) ≤ ({} : FlatColumn.Limits).maxChunkBytes := by decide
  refine ⟨by decide, ?_, size, size, ?_⟩
  · change ∀ tag ∈ [0, 3], tag = 0 ∨ tag = 3
    simp
  · intro fs wire f mem
    rw [wire.unique frame] at mem
    cases List.mem_singleton.mp mem
    exact ⟨rfl, by change 6 ≤ ({} : FlatColumn.Limits).maxPageBytes; decide⟩

private theorem zyFits (j : Fin zy.snapshot.metadata.rowGroups.length) : zyProjection.GroupFits {} j := by
  have first : j = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
  subst j
  intro i chunk span pos loc
  rcases i with ⟨_ | _ | k, h⟩
  · change some (column "z" 79) = some chunk at pos
    cases Option.some.inj pos
    change some ⟨79, 106⟩ = some span at loc
    cases Option.some.inj loc
    exact optionalFits "z" 79 (optionalFrames 79 (by decide +kernel) (by decide +kernel))
  · change some (column "y" 52) = some chunk at pos
    cases Option.some.inj pos
    change some ⟨52, 79⟩ = some span at loc
    cases Option.some.inj loc
    exact optionalFits "y" 52 (optionalFrames 52 (by decide +kernel) (by decide +kernel))
  · change k + 2 < 2 at h
    omega

/-- Independent file and selected page bytes yield exactly one typed batch and EOS. -/
theorem zyRead :
    FlatProjection.Events.readAll {} source #[2, 0] =
      .ok ⟨zy.schema, ⟨[zyProjection.groupBatch ⟨0, by decide⟩], .eos⟩⟩ := by
  have framed : Footer.Framed ({} : Footer.Limits).maxFooterBytes source ⟨106, 234⟩ := by
    constructor <;> decide +kernel
  have valid : Footer.FlatInt32Valid 106 32 metadata :=
    { footerValid with depthFits := by decide }
  exact FlatProjection.Events.readAll_int32_of_wire (checked := zy) (limits := {}) framed
    (by change Footer.Wire.Int32MetadataWire footerReader 0 (Footer.footerLength source) metadata
        rw [← framed.width]; exact fileMetadataWire)
    valid fileFits (by decide) zyProjection zyFits

private theorem batchInput_cast {s t : FlatProjection.Events.ToIpc.Schema} (h : s = t)
    (b : Silmaril.Relational.Scan.Columns s FlatProjection.Events.Cell) :
    FlatProjection.Events.ToIpc.batchInput (h ▸ b) = FlatProjection.Events.ToIpc.batchInput b := by
  cases h
  rfl

/-- Observe the actual typed source, before any writer runs. -/
theorem zySource :
    (FlatProjection.Events.readAll {} source #[2, 0]).map
      (fun a => (FlatProjection.Events.ToIpc.observation a.2, a.2.termination)) =
      .ok (⟨[⟨"z", true, .int32⟩, ⟨"y", true, .int32⟩],
        [⟨2, [.int32 [none, some 5], .int32 [some 5, none]]⟩]⟩, .eos) := by
  rw [zyRead]
  simp only [Except.map, FlatProjection.Events.ToIpc.observation, List.map_cons, List.map_nil,
    Int32Projection.groupBatch, batchInput_cast]
  rfl

/-- The projected group retains both null masks at the requested positions. -/
theorem zyGroup :
    (zy.readGroup {} 0).map FlatProjection.Events.ToIpc.batchInput =
      .ok ⟨2, [.int32 [none, some 5], .int32 [some 5, none]]⟩ := by
  have read := FlatProjection.Events.readGroup_int32_complete (limits := {}) zyProjection (by decide)
    ⟨0, by decide⟩ rfl (zyFits _)
  simp only [read, Except.map, Int32Projection.groupBatch, batchInput_cast]
  rfl

/-- GZIP x is not selected. Both optional columns contain only 5 when
present, so these ordered rows distinguish the two null masks. -/
theorem zyEquivalent :
    FlatProjection.Events.ToIpc.fields zyProjection.schema = [⟨"z", true, .int32⟩, ⟨"y", true, .int32⟩] ∧
      zyProjection.trace.rows.map (fun r => (r ⟨0, by decide⟩, r ⟨1, by decide⟩)) =
        [(none, some 5), (some 5, none)] ∧
      Arrow.Events.EventStream.Equivalent (FlatProjection.Events.readAll {} source #[2, 0])
        (.ok ⟨zyProjection.schema, zyProjection.trace⟩) := by
  have eos := congrArg Arrow.Events.Trace.termination
    (FlatProjection.Events.trace_int32_complete opened (by decide) zyProjection zyFits)
  exact ⟨rfl, rfl, FlatProjection.Events.readAll_int32_equivalent opened (by decide) zyProjection eos⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples
