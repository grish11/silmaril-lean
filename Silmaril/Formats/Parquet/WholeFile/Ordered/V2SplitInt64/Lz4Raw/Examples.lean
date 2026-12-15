module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Fixture

public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples

/-- Original PyArrow bytes yield two distinct complete batches through EOS. -/
theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧
      ∃ h : f.schema = schema, h ▸ f.groups = [batch false, batch true]) ∧
      readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Fixture.original

/-- The explicit REQUIRED root excludes a strict witness at these limits. -/
theorem outside_strict (f : File limits) : f.bytes ≠ source false :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Fixture.outside_strict f

/-- Reducing any aggregate cap below the exact cost prevents traversal. -/
theorem short_source (l : Limits) (same : l.snapshot = limits.snapshot)
    (short : l.maxFileBytes < 269 ∨ l.maxGroups < 2 ∨ l.maxRows < 8 ∨ l.maxCells < 8) :
    readAll l schema (source false) = .error (.input .budget) :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Fixture.short_source l same short

/-- One fewer cell than the exact group bound fails before emitting any batch. -/
theorem short_cells :
    readAll {limits with maxGroupCells := 4} schema (source false) =
      .ok ⟨schema, ⟨[], .readError (.decode 0 .cells)⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Fixture.short_cells

/-- The altered second frame and raw levels are valid. Its 16 lane bytes must cover three present slots. -/
theorem later_frame :
    Page.HeaderWire.ChunkFrames limits.column.framing (source true) ⟨44, 86⟩ [frame true true] ∧
    ByteStreamSplitPage.V2Int64.Lz4Raw.Sections (pageLimits limits.column).page .optional
      (source true) (frame true true) [true, true, true] (raw true) ∧
    (raw true).length = 16 :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Fixture.later_frame

/-- The synthetic second-page mask needs three words but receives only two.
The stream preserves exactly the first complete group and reports the second header. -/
theorem later_error :
    readAll limits schema (source true) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "i" 0 44 (.decode (.split (.scalar .truncated))))))⟩⟩ :=
  Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Fixture.later_error

end Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Lz4Raw.Examples
