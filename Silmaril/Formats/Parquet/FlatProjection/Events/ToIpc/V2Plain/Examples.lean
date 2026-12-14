module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Two projections of the unchanged mixed file. Read the second group
in reverse schema order, or just the optional leaf across both groups. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples

open FlatProjection.Events.ToIpc

private theorem fits : ¬ ({} : FlatProjection.Events.Limits).primitive.column.maxFileBytes < source.length :=
  by decide +kernel

def reversed : FlatProjection.Events.Checked :=
  ⟨snapshot, 2, Fin.cases (.int32 "y" .optional (leaves.binding ⟨1, by decide⟩))
    (Fin.cases (.int32 "x" .required (leaves.binding ⟨0, by decide⟩)) Fin.elim0)⟩

theorem openedReversed : FlatProjection.Events.openFile {} source #[1, 0] = .ok reversed := by
  unfold FlatProjection.Events.openFile
  dsimp only
  rw [ite_eq_right fits, checked]
  rfl

private theorem succeeds : (reversed.readGroup {} 1).toOption.isSome := by decide +kernel

/-- Specialize the independent ordered witness at any codec-0 chunk. -/
private theorem rawColumn (j : Fin snapshot.metadata.rowGroups.length) (i : Fin names.length)
    (raw : (snapshot.metadata.rowGroups[j.val].columns[i.val]?).map (·.metadata.codec) = some 0) :
    let g := snapshot.metadata.rowGroups[j.val]
    ∃ c s, g.columns[(leaves.binding i).columnOrdinal]? = some c ∧
      Column {} g c s .uncompressed ((expected[j.val]'j.isLt).map (· i))
        (leaves.layout i) (leaves.binding i) := by
  obtain ⟨cs, chunks⟩ := (selected.group j).2
  obtain ⟨spans, _, cols⟩ := chunks.columns
  obtain ⟨c, pos, col⟩ := cols i
  obtain ⟨_, _, _, pin, _⟩ := col.facts.2.1
  rw [pos, Option.map_some, pin] at raw
  have codec : cs i = .uncompressed := RequiredChunk.ChunkCodec.id_injective (Option.some.inj raw)
  rw [codec] at col
  exact ⟨c, spans i, by rw [leaves.ordinal]; exact pos, col⟩

private theorem eq_pair {α : Type} {xs : List α} {a b : α}
    (width : xs.length = 2) (fst : xs[0]? = some a) (snd : xs[1]? = some b) : xs = [a, b] := by
  rcases xs with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp_all

/-- Position 0 is optional y (footer ordinal 1). Position 1 is required x
(footer ordinal 0). Only group 1 is read. -/
theorem reversedBatch :
    fields reversed.schema = [⟨"y", true, .int32⟩, ⟨"x", false, .int32⟩] ∧
      (reversed.readGroup {} 1).map batchInput =
        .ok ⟨2, [.int32 [none, some 5], .int32 [some 2, some (-2)]]⟩ := by
  have success := succeeds
  cases read : reversed.readGroup {} 1 with
  | error _ => simp [read, Except.toOption] at success
  | ok batch =>
    obtain ⟨_, _, yPos, y⟩ := rawColumn ⟨1, by decide⟩ ⟨1, by decide⟩ rfl
    obtain ⟨_, _, xPos, x⟩ := rawColumn ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
    obtain ⟨yf, ys, count⟩ := batchInput_int32 (checked := reversed) (position := ⟨0, by decide⟩)
      rfl rfl yPos y read
    obtain ⟨xf, xs, _⟩ := batchInput_int32 (checked := reversed) (position := ⟨1, by decide⟩)
      rfl rfl xPos x read
    refine ⟨eq_pair (by simp [fields, reversed]) yf xf, ?_⟩
    have cols := eq_pair (batchInput_exact batch).2.1 ys xs
    exact congrArg Except.ok (congrArg₂ Arrow.MixedFlat.Timestamp.Batch.mk count cols)

/-- Project footer ordinal 1 at position 0 in every group. -/
def onlyY : FlatProjection.Events.Checked :=
  ⟨snapshot, 1, Fin.cases (.int32 "y" .optional (leaves.binding ⟨1, by decide⟩)) Fin.elim0⟩

theorem openedY : FlatProjection.Events.openFile {} source #[1] = .ok onlyY := by
  unfold FlatProjection.Events.openFile
  dsimp only
  rw [ite_eq_right fits, checked]
  rfl

/-- The two batches have the same length and present values but different null positions.
The kernel checks EOS. The independent witnesses determine the typed projection. -/
theorem onlyYStream :
    let trace := onlyY.trace {}
    FlatProjection.Events.readAll {} source #[1] = .ok ⟨onlyY.schema, trace⟩ ∧
      trace.termination = .eos ∧
      (observation trace).fields[0]? = some ⟨"y", true, .int32⟩ ∧
      (observation trace).batches.map (fun b => (b.rowCount, b.columns[0]?)) =
        [(2, some (.int32 [some 5, none])), (2, some (.int32 [none, some 5]))] := by
  have read := FlatProjection.Events.readAll_opened openedY
  have eos : (onlyY.trace {}).termination = .eos := by decide +kernel
  have raw : ∀ j : Fin snapshot.metadata.rowGroups.length,
      (snapshot.metadata.rowGroups[j.val].columns[1]?).map (·.metadata.codec) = some 0 := by decide
  let y : Fin names.length := ⟨1, by decide⟩
  let slots (j : Fin snapshot.metadata.rowGroups.length) := (expected[j.val]'j.isLt).map (· y)
  obtain ⟨_, field, _, batches⟩ := readAll_int32 (checked := onlyY) (position := ⟨0, by decide⟩)
    (binding := leaves.binding y) (expected := slots)
    openedY rfl (fun j => rawColumn j y (raw j)) read eos
  exact ⟨read, eos, field, batches⟩

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples
