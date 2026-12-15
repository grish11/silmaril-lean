module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Snappy.Ipc.ExampleInputs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Layout.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Examples

-- Identical ordered fields and cuts have identical target caps under either codec.
export V2SplitInt64.Snappy.Ipc.Examples (output)
open V2SplitInt64.Lz4Raw.Examples (limits source)
open V2SplitInt64.Lz4Raw.Examples renaming schema → expected, batch → sourceBatch

/-- The unchanged source yields a signed V5 stream with five-row and
three-row records and an eight-byte terminal envelope. -/
theorem original (mode : Mode) :
    let bytes := wire expected [sourceBatch false, sourceBatch true]
    convert mode limits output expected (source false) = .ok bytes ∧ bytes.len = 568 ∧
      ∃ t, Arrow.RecursiveSchema.Binary.Stream.read output.arrow bytes = .ok t ∧
        t.schema.fields = [.node "i" true (.wire .int64) []] ∧
        t.batches.map (·.observed) =
          [⟨5, [[some (.int64 Int64.minValue)], [none], [some (.int64 Int64.maxValue)],
             [some (.int64 0)], [some (.int64 0)]]⟩,
           ⟨3, [[some (.int64 (-81985529216486895))], [none], [some (.int64 0)]]⟩] ∧
        t.terminal = .eos 2 560 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Fixture.original mode

/-- Synthetic footer counts at the original schema. An admitted zero-row
group consumes an additional record even though it has no values. -/
theorem empty_sizes : wireSize expected [] = 168 ∧ wireSize expected [0] = 328 := by
  decide +kernel

/-- Each source gate precedes every target cap. -/
theorem short_source (mode : Mode) (o : Output) (l : Lz4Raw.Limits) (same : l.snapshot = limits.snapshot)
    (short : l.maxFileBytes < 269 ∨ l.maxGroups < 2 ∨ l.maxRows < 8 ∨ l.maxCells < 8) :
    convert mode l o expected (source false) = .error (.source (.input .budget)) := by
  rw [convert, Lz4Raw.Examples.short_source l same short]

private theorem selected (mode : Mode) : mode.layoutOK limits expected (source false) = true := by
  cases mode
  · rfl
  · exact Layout.Examples.original.2.1

theorem short_bytes (mode : Mode) :
    convert mode limits {output with maxBytes := 567} expected (source false) = .error (.target (.size 567 568)) := by
  simp only [convert, Lz4Raw.Examples.original.2, selected, ↓reduceIte]
  rfl

theorem short_rows (mode : Mode) :
    convert mode limits {output with totalRows := 7} expected (source false) =
      .error (.target (.ipc (.limit .totalRows))) := by
  simp only [convert, Lz4Raw.Examples.original.2, selected, ↓reduceIte]
  rfl

theorem short_cells (mode : Mode) :
    convert mode limits {output with totalCells := 7} expected (source false) =
      .error (.target (.ipc (.limit .totalCells))) := by
  simp only [convert, Lz4Raw.Examples.original.2, selected, ↓reduceIte]
  rfl

theorem short_batches (mode : Mode) :
    convert mode limits {output with arrow.schema.ipc.batches := 1} expected (source false) =
      .error (.target (.ipc (.limit .batches))) := by
  simp only [convert, Lz4Raw.Examples.original.2, selected, ↓reduceIte]
  rfl

/-- Synthetic edits at bytes 54 and 69 leave the native source with one
complete batch. Conversion returns only the error for every output budget. -/
theorem later_error (mode : Mode) (o : Output) :
    convert mode limits o expected (source true) = .error (.source
      (.decode 1 (.column (.page 1 0 "i" 0 44 (.decode (.split (.scalar .truncated))))))) :=
  read_error V2SplitInt64.Lz4Raw.Examples.later_error

/-- A synthetic short expanded or stored total changes no source values.
The layout gate refuses it before any target cap is considered. -/
theorem wrong_total (stored : Bool) (o : Output) :
    convert .requireLayout limits o expected (Layout.Examples.shortSource stored) = .error .layout ∧
      convert .valuesOnly limits o expected (Layout.Examples.shortSource stored) =
        convert .valuesOnly limits o expected (source false) := by
  obtain ⟨_, _, bad, same⟩ := Layout.Examples.wrong_total stored
  simp [convert, same, Lz4Raw.Examples.original.2, Mode.layoutOK, bad]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Ipc.Examples
