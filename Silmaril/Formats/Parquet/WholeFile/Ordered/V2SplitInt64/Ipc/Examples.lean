module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.ExampleInputs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Layout.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Examples

open V2SplitInt64.Examples (limits source)
open V2SplitInt64.Examples renaming schema → expected, batch → sourceBatch

/-- The unchanged source yields a signed V5 stream with two distinct
three-row records and an eight-byte terminal envelope. -/
theorem original :
    let bytes := wire expected [sourceBatch false, sourceBatch true]
    convert limits output expected (source false) = .ok bytes ∧ bytes.len = 552 ∧
      ∃ t, Arrow.RecursiveSchema.Binary.Stream.read output.arrow bytes = .ok t ∧
        t.schema.fields = [.node "i" true (.wire .int64) []] ∧
        t.batches.map (·.observed) =
          [⟨3, [[some (.int64 Int64.minValue)], [none], [some (.int64 Int64.maxValue)]]⟩,
           ⟨3, [[some (.int64 (-81985529216486895))], [none], [some (.int64 0)]]⟩] ∧
        t.terminal = .eos 2 544 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Fixture.original

/-- Synthetic writer inputs with the same schema and no rows have
different checked encodings when one includes an empty batch. -/
theorem empty_shapes :
    emit output (s := expected) [] = .ok (wire expected []) ∧ (wire expected []).len = 168 ∧
      emit output [zero] = .ok (wire expected [zero]) ∧ (wire expected [zero]).len = 328 ∧
      wire expected [zero] ≠ wire expected [] :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Fixture.empty_shapes

theorem short_bytes :
    convert limits {output with maxBytes := 551} expected (source false) = .error (.size 551 552) := by
  unfold convert
  rw [V2SplitInt64.Examples.original.2]
  rfl

theorem short_rows :
    convert limits {output with totalRows := 5} expected (source false) =
      .error (.ipc (.limit .totalRows)) := by
  unfold convert
  rw [V2SplitInt64.Examples.original.2]
  rfl

theorem short_cells :
    convert limits {output with totalCells := 5} expected (source false) =
      .error (.ipc (.limit .totalCells)) := by
  unfold convert
  rw [V2SplitInt64.Examples.original.2]
  rfl

theorem short_batches :
    convert limits {output with arrow.schema.ipc.batches := 1} expected (source false) =
      .error (.ipc (.limit .batches)) := by
  unfold convert
  rw [V2SplitInt64.Examples.original.2]
  rfl

/-- Synthetic edits at bytes 56 and 71 leave the native source with one
complete batch. Conversion returns only the error for every output budget. -/
theorem later_error (o : Output) :
    convert limits o expected (source true) = .error (.source
      (.decode 1 (.column (.page 1 0 "i" 0 46 (.decode (.split (.scalar .truncated))))))) :=
  read_error V2SplitInt64.Examples.later_error

/-- Either synthetic group total (byte 215 or 221) violates layout
while preserving conversion at every output budget. -/
theorem wrong_total (stored : Bool) (o : Output) :
    Layout.check limits expected (Layout.Examples.shortSource stored) = false ∧
      convert limits o expected (Layout.Examples.shortSource stored) = convert limits o expected (source false) := by
  refine ⟨(Layout.Examples.wrong_total stored).2.2.1, ?_⟩
  unfold convert
  rw [(Layout.Examples.wrong_total stored).2.2.2]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Ipc.Examples
