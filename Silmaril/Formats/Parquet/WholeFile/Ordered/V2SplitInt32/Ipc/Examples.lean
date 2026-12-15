module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Layout.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Examples

open V2SplitInt32.Examples (limits source)
open V2SplitInt32.Examples renaming schema → expected, batch → sourceBatch

/-- Exact caps for both three-row records of the unchanged 255-byte file. -/
@[expose] def output : Output :=
  ⟨{schema.ipc := ⟨152, 24, 1, 3, 2⟩, schema.depth := 1, slots := 3}, 6, 6, 536⟩

/-- Synthetic empty record under the same schema. -/
@[expose] def zero : Silmaril.Relational.Scan.Columns expected Cell := ⟨0, fun _ => [], fun _ => rfl⟩

private theorem recordCaps (n : Nat) (h : n = 3 ∨ n = 0) : RecordBounds output.arrow expected.width n := by
  rcases h with rfl | rfl <;> constructor <;> decide +kernel

private theorem caps (ns : List Nat) (h : ns = [3, 3] ∨ ns = [] ∨ ns = [0]) : Bounds output expected ns := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun n mem => recordCaps n ?_⟩
  all_goals rcases h with rfl | rfl | rfl <;> first | decide +kernel | simp_all

/-- The unchanged source yields a signed V5 stream with two distinct
three-row records and an eight-byte terminal envelope. -/
theorem original :
    let bytes := wire expected [sourceBatch false, sourceBatch true]
    convert limits output expected (source false) = .ok bytes ∧ bytes.len = 536 ∧
      ∃ t, Arrow.RecursiveSchema.Binary.Stream.read output.arrow bytes = .ok t ∧
        t.schema.fields = [.node "i" true (.wire .int32) []] ∧
        t.batches.map (·.observed) =
          [⟨3, [[some (.int32 Int32.minValue)], [none], [some (.int32 Int32.maxValue)]]⟩,
           ⟨3, [[some (.int32 (-19088743))], [none], [some (.int32 0)]]⟩] ∧
        t.terminal = .eos 2 528 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Fixture.original output (caps [3, 3] (.inl rfl))

/-- Synthetic writer inputs with the same schema and no rows have
different checked encodings when one includes an empty batch. -/
theorem empty_shapes :
    emit output (s := expected) [] = .ok (wire expected []) ∧ (wire expected []).len = 168 ∧
      emit output [zero] = .ok (wire expected [zero]) ∧ (wire expected [zero]).len = 328 ∧
      wire expected [zero] ≠ wire expected [] :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Fixture.empty_shapes output zero rfl
    (caps [] (.inr (.inl rfl))) (caps [0] (.inr (.inr rfl)))

theorem short_bytes :
    convert limits {output with maxBytes := 535} expected (source false) = .error (.size 535 536) := by
  unfold convert
  rw [V2SplitInt32.Examples.original.2]
  rfl

theorem short_rows :
    convert limits {output with totalRows := 5} expected (source false) =
      .error (.ipc (.limit .totalRows)) := by
  unfold convert
  rw [V2SplitInt32.Examples.original.2]
  rfl

theorem short_cells :
    convert limits {output with totalCells := 5} expected (source false) =
      .error (.ipc (.limit .totalCells)) := by
  unfold convert
  rw [V2SplitInt32.Examples.original.2]
  rfl

theorem short_batches :
    convert limits {output with arrow.schema.ipc.batches := 1} expected (source false) =
      .error (.ipc (.limit .batches)) := by
  unfold convert
  rw [V2SplitInt32.Examples.original.2]
  rfl

/-- Synthetic edits at bytes 48 and 63 leave the native source with one
complete batch. Conversion returns only the error for every output budget. -/
theorem later_error (o : Output) :
    convert limits o expected (source true) = .error (.source
      (.decode 1 (.column (.page 1 0 "i" 0 38 (.decode (.split (.scalar .truncated))))))) :=
  read_error V2SplitInt32.Examples.later_error

/-- Either synthetic group total (byte 199 or 205) violates layout
while preserving conversion at every output budget. -/
theorem wrong_total (stored : Bool) (o : Output) :
    Layout.check limits expected (Layout.Examples.shortSource stored) = false ∧
      convert limits o expected (Layout.Examples.shortSource stored) = convert limits o expected (source false) := by
  refine ⟨(Layout.Examples.wrong_total stored).2.2.1, ?_⟩
  unfold convert
  rw [(Layout.Examples.wrong_total stored).2.2.2]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Examples
