module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Examples

/-- Original PyArrow bytes yield two distinct complete batches through EOS. -/
theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧
      ∃ h : f.schema = schema, h ▸ f.groups = [batch false, batch true]) ∧
      readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Fixture.original

/-- The explicit REQUIRED root excludes a strict witness at these limits. -/
theorem outside_strict (f : File limits) : f.bytes ≠ source false :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Fixture.outside_strict f

/-- One fewer cell than the exact group bound fails before emitting any batch. -/
theorem short_cells :
    readAll {limits with maxGroupCells := 2} schema (source false) =
      .ok ⟨schema, ⟨[], .readError (.decode 0 .cells)⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Fixture.short_cells

/-- The synthetic corruption edits only the second null count and definition
mask. All other bytes, including the footer, are unchanged. -/
theorem later_edits :
    (source true).toList = ((source false).toList.set 48 0).set 63 7 := by
  simp only [source, Bytes.toList_ofList]
  rfl

/-- The altered second frame and raw levels are valid. Its 8 lane bytes must cover three present slots. -/
theorem later_frame :
    Page.HeaderWire.ChunkFrames limits.column.framing (source true) ⟨38, 72⟩ [frame true true] ∧
    ByteStreamSplitPage.V2Float.Sections (pageLimits limits.column).page .optional
      (source true) (frame true true) [true, true, true] (raw true) ∧
    (raw true).length = 8 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Fixture.later_frame

/-- The synthetic second-page mask needs three words but receives only two.
The stream preserves exactly the first complete group and reports the second header. -/
theorem later_error :
    readAll limits schema (source true) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "i" 0 38 (.decode (.split (.scalar .truncated))))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Fixture.later_error

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Examples
