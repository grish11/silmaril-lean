module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Examples
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Layout.Examples
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Examples

open V2Float.Examples (limits source)
open V2Float.Examples renaming schema → expected, batch → sourceBatch

/-- Tight record, aggregate and full-stream limits for the unchanged 255-byte file. -/
@[expose] def output : Output := ⟨⟨⟨152, 24, 1, 3, 2⟩, 6, 6⟩, 512⟩

/-- Two distinct three-row records preserve both signed zeros, both NaN payloads and the nulls. -/
theorem original :
    let bytes := wire [sourceBatch false, sourceBatch true]
    convert limits output expected (source false) = .ok bytes ∧ bytes.len = 512 ∧
      read output bytes = .ok ([⟨"f", true⟩],
        [⟨3, [[some 0x80000000], [none], [some 0x7fc12345]]⟩,
         ⟨3, [[some 0xffc54321], [none], [some 0]]⟩]) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Fixture.original

theorem short_bytes :
    convert limits {output with maxBytes := 511} expected (source false) = .error (.size 511 512) := by
  unfold convert
  rw [V2Float.Examples.original.2]
  rfl

theorem short_rows :
    convert limits {output with arrow.totalRows := 5} expected (source false) =
      .error (.ipc (.limit .totalRows)) := by
  unfold convert
  rw [V2Float.Examples.original.2]
  rfl

theorem short_cells :
    convert limits {output with arrow.totalCells := 5} expected (source false) =
      .error (.ipc (.limit .totalCells)) := by
  unfold convert
  rw [V2Float.Examples.original.2]
  rfl

theorem short_batches :
    convert limits {output with arrow.ipc.batches := 1} expected (source false) =
      .error (.ipc (.limit .batches)) := by
  unfold convert
  rw [V2Float.Examples.original.2]
  rfl

/-- Synthetic edits at bytes 48 and 63 leave the native source with one
complete batch. Conversion returns only the error for every output budget. -/
theorem later_error (o : Output) :
    convert limits o expected (source true) = .error (.source
      (.decode 1 (.column (.page 1 0 "f" 0 38 (.decode (.float (.scalar .truncated))))))) :=
  read_error V2Float.Examples.later_error

/-- The synthetic group total at byte 205 violates the independent layout
restriction but cannot change conversion at any output budget. -/
theorem wrong_total (o : Output) :
    Layout.check limits expected Layout.Examples.shortSource = false ∧
      convert limits o expected Layout.Examples.shortSource = convert limits o expected (source false) := by
  refine ⟨Layout.Examples.wrong_total.2.2.1, ?_⟩
  unfold convert
  rw [Layout.Examples.wrong_total.2.2.2]

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Examples
