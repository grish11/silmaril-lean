module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.ExampleBytes
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Thms
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Oracle

public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Examples

/-- PyArrow's first data page consumes three IDs. The second consumes
three new PLAIN words. Each page has four slots, including one null. -/
theorem scan (tail : List UInt8) :
    (∃ d i p, ColumnWire limits (source tail) 93 ⟨"x", .optional⟩ 8 column ⟨4, 93⟩ d [.indexed i, .plain p] ∧
      d.entries = #[7, -4] ∧ i.indices = [0, 1, 0] ∧ p.words.length = 12 ∧ i.slots ++ p.slots = slots) ∧
    DictionaryChunk.scanColumn limits (source tail) 93 ⟨"x", .optional⟩ 8 column = .ok slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Oracle.scan tail

/-- Changing only the ID width at offset 52 preserves framing but fails
the indexed page. PLAIN is selected by the page tag, never by failure. -/
theorem bad_width :
    DictionaryChunk.scanColumn limits (source [] 33) 93 ⟨"x", .optional⟩ 8 column =
      .error (.dictionaryPage (.hybrid .invalidWidth)) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Fallback.Oracle.bad_width

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Fallback.Examples
