module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Thms

namespace Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.Fixture

open Silmaril.Formats
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary hiding emit Admitted
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream
open Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema

public theorem sample (fs : List Declaration) (xs : List Batch)
    (names : ∀ b ∈ xs, b.columns.map Record.Column.field = fs)
    (schema : fs.length = 2 ∧ schemaSize fs = 192 ∧ ∀ f ∈ fs, WidthOK f.width)
    (slots : ∀ b ∈ xs, (∀ c ∈ b.columns, c.Shape b.rows) ∧ b.rows ≤ 2 ∧
      Record.bodyExtent b.rows b.columns ≤ 40)
    (cuts : xs.map Batch.rows = [2, 0, 2]) (size : byteCount fs xs = 912) :
    let l : Limits := ⟨⟨{
      fields := 2, rows := 2, metadataBytes := 200, bodyBytes := 40,
      batches := 3}, 4, 8⟩, 912⟩
    Admitted l fs xs := by
  obtain ⟨count, head, widths⟩ := schema
  refine ⟨⟨widths, by rw [count], by rw [head]; decide, by rw [head]; decide⟩, ?_, ?_⟩
  · intro b mem
    obtain ⟨shape, rows, body⟩ := slots b mem
    have n : b.columns.length = 2 := by rw [← names b mem, List.length_map] at count; exact count
    refine ⟨names b mem, shape, ?_⟩
    rw [n]
    exact ⟨rows, by omega, by decide, by decide, by decide, body, by omega⟩
  · rw [count, cuts, size]
    constructor <;> decide

end Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream.Fixture
