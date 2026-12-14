module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Examples
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Codec.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Groups.Examples
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.FlatProjection.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Project the second group of the unchanged mixed file in reverse schema order. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples

open FlatProjection.Events.ToIpc

def reversed : FlatProjection.Events.Checked :=
  ⟨snapshot, 2, Fin.cases (.int32 "y" .optional (leaves.binding ⟨1, by decide⟩))
    (Fin.cases (.int32 "x" .required (leaves.binding ⟨0, by decide⟩)) Fin.elim0)⟩

theorem openedReversed : FlatProjection.Events.openFile {} source #[1, 0] = .ok reversed := by
  unfold FlatProjection.Events.openFile
  dsimp only
  have fits : ¬ ({} : FlatProjection.Events.Limits).primitive.column.maxFileBytes < source.length := by decide +kernel
  rw [ite_eq_right fits]
  rw [checked]
  rfl

private theorem succeeds : (reversed.readGroup {} 1).toOption.isSome := by decide +kernel

/-- The second group's footer pins both independent chunk witnesses to codec 0. -/
private theorem secondColumn (i : Fin names.length) :
    ∃ c s, second.columns[(leaves.binding i).columnOrdinal]? = some c ∧
      Column {} second c s .uncompressed ((expected[1]'(by decide)).map (· i))
        (leaves.layout i) (leaves.binding i) := by
  obtain ⟨cs, chunks⟩ := (selected.group ⟨1, by decide⟩).2
  obtain ⟨spans, _, cols⟩ := chunks.columns
  obtain ⟨c, pos, col⟩ := cols i
  have raw : ∀ k ∈ second.columns, k.metadata.codec = 0 := by decide
  obtain ⟨_, _, _, pin, _⟩ := col.facts.2.1
  have codec : cs i = .uncompressed :=
    RequiredChunk.ChunkCodec.id_injective (pin.symm.trans (raw c (List.mem_of_getElem? pos)))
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
    obtain ⟨_, _, yPos, y⟩ := secondColumn ⟨1, by decide⟩
    obtain ⟨_, _, xPos, x⟩ := secondColumn ⟨0, by decide⟩
    obtain ⟨yf, ys, count⟩ := batchInput_int32 (checked := reversed) (position := ⟨0, by decide⟩)
      rfl rfl yPos y read
    obtain ⟨xf, xs, _⟩ := batchInput_int32 (checked := reversed) (position := ⟨1, by decide⟩)
      rfl rfl xPos x read
    refine ⟨eq_pair (by simp [fields, reversed]) yf xf, ?_⟩
    have cols := eq_pair (batchInput_exact batch).2.1 ys xs
    exact congrArg Except.ok (congrArg₂ Arrow.MixedFlat.Timestamp.Batch.mk count cols)

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.GroupExamples
