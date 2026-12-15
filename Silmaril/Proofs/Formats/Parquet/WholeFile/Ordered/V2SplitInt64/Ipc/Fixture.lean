module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.ExampleInputs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Examples

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Fixture

open Silmaril.Formats
open Parquet.WholeFile.Ordered.V2SplitInt64.Ipc
open Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Examples
open Parquet.WholeFile.Ordered.V2SplitInt64.Examples (limits source)
open Parquet.WholeFile.Ordered.V2SplitInt64.Examples renaming schema → expected, batch → sourceBatch

private theorem bounds (ns : List Nat) (cuts : ns = [3, 3] ∨ ns = [] ∨ ns = [0]) :
    Bounds output expected ns := by
  have records : ∀ n ∈ ns, RecordBounds output.arrow expected.width n := by
    intro n mem
    have sizes : n = 3 ∨ n = 0 := by rcases cuts with rfl | rfl | rfl <;> simp_all
    rcases sizes with rfl | rfl <;> constructor <;> decide
  refine ⟨by constructor <;> decide +kernel, ?_, ?_, ?_, ?_, records⟩
  all_goals rcases cuts with rfl | rfl | rfl <;> decide +kernel

public theorem original :
    let bytes := wire expected [sourceBatch false, sourceBatch true]
    convert limits output expected (source false) = .ok bytes ∧ bytes.len = 552 ∧
      ∃ t, Arrow.RecursiveSchema.Binary.Stream.read output.arrow bytes = .ok t ∧
        t.schema.fields = [.node "i" true (.wire .int64) []] ∧
        t.batches.map (·.observed) =
          [⟨3, [[some (.int64 Int64.minValue)], [none], [some (.int64 Int64.maxValue)]]⟩,
           ⟨3, [[some (.int64 (-81985529216486895))], [none], [some (.int64 0)]]⟩] ∧
        t.terminal = .eos 2 544 := by
  intro bytes
  obtain ⟨⟨src, footer, md, framed, grammar, valid, sch, leaves, groups, ordered⟩, rfl, rfl, eq, events⟩ :=
    Parquet.WholeFile.Ordered.V2SplitInt64.Examples.original.1
  cases eq
  cases events
  let f : Parquet.WholeFile.Ordered.V2SplitInt64.File limits .compatible :=
    ⟨_, footer, _, framed, grammar, valid, expected, leaves, _, ordered⟩
  obtain ⟨written, size, t, read, _, fields, _, batches, _, _, end_, _⟩ :=
    convert_file f (bounds [3, 3] (.inl rfl))
  have len : bytes.len = 552 := size.trans (show wireSize expected [3, 3] = 552 by decide +kernel)
  refine ⟨written, len, t, read, ?_, ?_, ?_⟩
  · rw [fields]; rfl
  · rw [batches]; rfl
  · change t.terminal = .eos 2 (bytes.len - 8) at end_
    rw [len] at end_
    exact end_

public theorem empty_shapes :
    emit output (s := expected) [] = .ok (wire expected []) ∧ (wire expected []).len = 168 ∧
      emit output [zero] = .ok (wire expected [zero]) ∧ (wire expected [zero]).len = 328 ∧
      wire expected [zero] ≠ wire expected [] := by
  obtain ⟨absent, a⟩ := emit_exact (gs := []) (by simp) (bounds [] (.inr (.inl rfl)))
  have cap := bounds [0] (.inr (.inr rfl))
  have slots : RequiredSlots zero := by intro i req x hx; cases hx
  obtain ⟨one, b⟩ := emit_exact (gs := [zero]) (by simpa using slots) cap
  refine ⟨absent, a.trans (by decide +kernel), one, b.trans (by decide +kernel), ?_⟩
  exact (zero_record (ipc := output.arrow) zero rfl (cap.records 0 (by simp))).2.2

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Fixture
