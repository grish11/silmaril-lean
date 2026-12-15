module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Examples

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Fixture

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2SplitInt32.Ipc
open Parquet.WholeFile.Ordered.V2SplitInt32.Examples (limits source)
open Parquet.WholeFile.Ordered.V2SplitInt32.Examples renaming schema → expected, batch → sourceBatch

public theorem original (output : Output) (cap : Bounds output expected [3, 3]) :
    let bytes := wire expected [sourceBatch false, sourceBatch true]
    convert limits output expected (source false) = .ok bytes ∧ bytes.len = 536 ∧
      ∃ t, Arrow.RecursiveSchema.Binary.Stream.read output.arrow bytes = .ok t ∧
        t.schema.fields = [.node "i" true (.wire .int32) []] ∧
        t.batches.map (·.observed) =
          [⟨3, [[some (.int32 Int32.minValue)], [none], [some (.int32 Int32.maxValue)]]⟩,
           ⟨3, [[some (.int32 (-19088743))], [none], [some (.int32 0)]]⟩] ∧
        t.terminal = .eos 2 528 := by
  intro bytes
  obtain ⟨⟨src, footer, md, framed, grammar, valid, sch, leaves, groups, ordered⟩, rfl, rfl, eq, events⟩ :=
    Parquet.WholeFile.Ordered.V2SplitInt32.Examples.original.1
  cases eq
  cases events
  let f : Parquet.WholeFile.Ordered.V2SplitInt32.File limits .compatible :=
    ⟨_, footer, _, framed, grammar, valid, expected, leaves, _, ordered⟩
  obtain ⟨written, size, t, read, _, fields, _, batches, _, _, end_, _⟩ :=
    convert_file f cap
  have len : bytes.len = 536 := size.trans (show wireSize expected [3, 3] = 536 by decide +kernel)
  refine ⟨written, len, t, read, ?_, ?_, ?_⟩
  · rw [fields]; rfl
  · rw [batches]; rfl
  · change t.terminal = .eos 2 (bytes.len - 8) at end_
    rw [len] at end_
    exact end_

public theorem empty_shapes (output : Output)
    (zero : Silmaril.Relational.Scan.Columns expected Parquet.WholeFile.Ordered.V2SplitInt32.Cell)
    (empty : zero.rowCount = 0) (none : Bounds output expected []) (cap : Bounds output expected [0]) :
    emit output (s := expected) [] = .ok (wire expected []) ∧ (wire expected []).len = 168 ∧
      emit output [zero] = .ok (wire expected [zero]) ∧ (wire expected [zero]).len = 328 ∧
      wire expected [zero] ≠ wire expected [] := by
  have slots : RequiredSlots zero := by intro i req; cases req
  obtain ⟨absent, a⟩ := emit_exact (gs := []) (by simp) none
  obtain ⟨one, b⟩ := emit_exact (gs := [zero]) (by simpa using slots) (by simpa [cuts, empty] using cap)
  have size : cuts [zero] = [0] := by simp [cuts, empty]
  rw [size] at b
  exact ⟨absent, a.trans (by decide +kernel), one, b.trans (by decide +kernel),
    fun h => (zero_record zero empty cap).2.2.2.ne' (congrArg KBytes.len h)⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Fixture
