module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.ExampleInputs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Layout.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Examples

open V2SplitInt64.Snappy.Examples (limits source)
open V2SplitInt64.Snappy.Examples renaming schema → expected, batch → sourceBatch

/-- The unchanged source yields a signed V5 stream with five-row and
three-row records and an eight-byte terminal envelope. -/
theorem original :
    let bytes := wire expected [sourceBatch false, sourceBatch true]
    convert limits output expected (source false) = .ok bytes ∧ bytes.len = 568 ∧
      ∃ t, Arrow.RecursiveSchema.Binary.Stream.read output.arrow bytes = .ok t ∧
        t.schema.fields = [.node "i" true (.wire .int64) []] ∧
        t.batches.map (·.observed) =
          [⟨5, [[some (.int64 Int64.minValue)], [none], [some (.int64 Int64.maxValue)],
             [some (.int64 0)], [some (.int64 0)]]⟩,
           ⟨3, [[some (.int64 (-81985529216486895))], [none], [some (.int64 0)]]⟩] ∧
        t.terminal = .eos 2 560 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Fixture.original

/-- Each source gate precedes every target cap. -/
theorem short_source (o : Output) (l : Snappy.Limits) (same : l.snapshot = limits.snapshot)
    (short : l.maxFileBytes < 269 ∨ l.maxGroups < 2 ∨ l.maxRows < 8 ∨ l.maxCells < 8) :
    convert l o expected (source false) = .error (.source (.input .budget)) := by
  rw [convert, Snappy.Examples.short_source l same short]

theorem short_bytes :
    convert limits {output with maxBytes := 567} expected (source false) = .error (.target (.size 567 568)) := by
  rw [convert, Snappy.Examples.original.2]
  rfl

theorem short_rows :
    convert limits {output with totalRows := 7} expected (source false) =
      .error (.target (.ipc (.limit .totalRows))) := by
  rw [convert, Snappy.Examples.original.2]
  rfl

theorem short_cells :
    convert limits {output with totalCells := 7} expected (source false) =
      .error (.target (.ipc (.limit .totalCells))) := by
  rw [convert, Snappy.Examples.original.2]
  rfl

theorem short_batches :
    convert limits {output with arrow.schema.ipc.batches := 1} expected (source false) =
      .error (.target (.ipc (.limit .batches))) := by
  rw [convert, Snappy.Examples.original.2]
  rfl

/-- Synthetic edits at bytes 54 and 69 leave the native source with one
complete batch. Conversion returns only the error for every output budget. -/
theorem later_error (o : Output) :
    convert limits o expected (source true) = .error (.source
      (.decode 1 (.column (.page 1 0 "i" 0 44 (.decode (.split (.scalar .truncated))))))) :=
  read_error V2SplitInt64.Snappy.Examples.later_error

/-- Either synthetic group total (byte 213 or 219) violates layout
while preserving conversion at every output budget. -/
theorem wrong_total (stored : Bool) (o : Output) :
    Layout.check limits expected (Layout.Examples.shortSource stored) = false ∧
      convert limits o expected (Layout.Examples.shortSource stored) = convert limits o expected (source false) := by
  refine ⟨(Layout.Examples.wrong_total stored).2.2.1, ?_⟩
  unfold convert
  rw [(Layout.Examples.wrong_total stored).2.2.2]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.Examples
