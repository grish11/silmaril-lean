module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Layout.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Examples

open V2Double.Examples (limits source)
open V2Double.Examples renaming schema → expected, batch → sourceBatch

/-- Tight record, aggregate and full-stream limits for the unchanged 271-byte file. -/
@[expose] def output : Output :=
  ⟨{schema.ipc := ⟨152, 32, 1, 3, 2⟩, schema.depth := 1, slots := 3}, 6, 6, 528⟩

/-- Two distinct three-row records preserve both signed zeros, both NaN payloads and the nulls. -/
theorem original :
    let bytes := wire [sourceBatch false, sourceBatch true]
    convert limits output expected (source false) = .ok bytes ∧ bytes.len = 528 ∧
      read output bytes = .ok ([⟨"d", true⟩],
        [⟨3, [[some 0x8000000000000000], [none], [some 0x7ff123456789abcd]]⟩,
         ⟨3, [[some 0xfff8fedcba987654], [none], [some 0]]⟩]) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Fixture.original

theorem short_bytes :
    convert limits {output with maxBytes := 527} expected (source false) = .error (.size 527 528) := by
  unfold convert
  rw [V2Double.Examples.original.2]
  rfl

theorem short_rows :
    convert limits {output with totalRows := 5} expected (source false) =
      .error (.ipc (.limit .totalRows)) := by
  unfold convert
  rw [V2Double.Examples.original.2]
  rfl

theorem short_cells :
    convert limits {output with totalCells := 5} expected (source false) =
      .error (.ipc (.limit .totalCells)) := by
  unfold convert
  rw [V2Double.Examples.original.2]
  rfl

theorem short_batches :
    convert limits {output with arrow.schema.ipc.batches := 1} expected (source false) =
      .error (.ipc (.limit .batches)) := by
  unfold convert
  rw [V2Double.Examples.original.2]
  rfl

/-- Synthetic edits at bytes 56 and 71 leave the native source with one
complete batch. Conversion returns only the error for every output budget. -/
theorem later_error (o : Output) :
    convert limits o expected (source true) = .error (.source
      (.decode 1 (.column (.page 1 0 "d" 0 46 (.decode (.split (.scalar .truncated))))))) :=
  read_error V2Double.Examples.later_error

/-- Either synthetic group total (byte 215 or 221) violates layout
while preserving conversion at every output budget. -/
theorem wrong_total (stored : Bool) (o : Output) :
    Layout.check limits expected (Layout.Examples.shortSource stored) = false ∧
      convert limits o expected (Layout.Examples.shortSource stored) = convert limits o expected (source false) := by
  refine ⟨(Layout.Examples.wrong_total stored).2.2.1, ?_⟩
  unfold convert
  rw [(Layout.Examples.wrong_total stored).2.2.2]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Examples
