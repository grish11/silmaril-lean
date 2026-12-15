module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.ExampleBytes
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Thms
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Oracle

public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Examples

/-- Both pages consume three IDs for four slots. The chunk stops at offset 84,
independently of the footer bytes that follow. -/
theorem scan (tail : List UInt8) :
    (∃ d bs, ColumnWire limits (source tail) 84 ⟨"x", .optional⟩ 8 column ⟨4, 84⟩ d bs ∧
      d.entries = #[7, -4] ∧ bs.map Block.indices = [[0, 1, 0], [1, 0, 1]] ∧
      bs.flatMap Block.slots = slots) ∧
    DictionaryChunk.scanColumn limits (source tail) 84 ⟨"x", .optional⟩ 8 column = .ok slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Oracle.scan tail

/-- Two bits can represent ID 2, but the dictionary ends at ID 1. -/
theorem past_end :
    let bad := Bytes.ofList ((source []).toList.take 81 ++ [2, 6, 2])
    DictionaryChunk.scanColumn limits bad 84 ⟨"x", .optional⟩ 8 column =
      .error (.dictionaryPage (.outOfBounds 2)) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Oracle.past_end

/-- A width-zero run of three IDs needs no value octet. The extra zero
is inside the page's advertised size and is still rejected. -/
theorem trailing :
    let bad := Bytes.ofList ((source []).toList.take 81 ++ [0, 6, 0])
    DictionaryChunk.scanColumn limits bad 84 ⟨"x", .optional⟩ 8 column =
      .error (.dictionaryPage (.hybrid .trailingBytes)) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Oracle.trailing

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Examples
