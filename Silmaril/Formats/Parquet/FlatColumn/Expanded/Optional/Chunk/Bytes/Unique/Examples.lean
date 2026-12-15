module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Examples
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Chunk.Bytes.Unique.Thms

/-! Null positions in the existing two-page optional chunk. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunkBytesExamples

open PageBody (table)
open OptionalChunk

/-- The byte witness fixes every slot even if the row count is left open. -/
theorem slots_iff (slots : List (Option Int32)) :
    (∃ n, ChunkBytes table 0 {} source chunk n slots) ↔ slots = expected := by
  refine ⟨fun ⟨_, h⟩ => ChunkBytes.unique .uncompressed h chunkBytes, ?_⟩
  rintro rfl
  exact ⟨4, chunkBytes⟩

/-- Moving the first null before 5 preserves both counts and all present
values in order, but violates the definition levels of the first page. -/
theorem rejects_moved_null :
    let moved : List (Option Int32) := [none, some 5, none, some 9]
    moved.length = expected.length ∧ moved.count none = expected.count none ∧
    moved.filterMap id = expected.filterMap id ∧
    ¬ ∃ n, ChunkBytes table 0 {} source chunk n moved := by
  dsimp only
  rw [slots_iff]
  decide

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OptionalChunkBytesExamples
