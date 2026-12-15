module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Thms
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Examples
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Oracle

public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Examples

open DictionaryChunk.V2.Snappy.Examples (source column limits stop)

/-- The unmodified PyArrow chunk and the variant with compressed IDs
return identical ordered nullable slots at the exact chunk caps. -/
theorem scan (c : Bool) (tail : List UInt8) :
    scanColumn limits ⟨stop c - 4, 89⟩ (source c tail) (stop c) ⟨"x", .optional⟩ 8 (column c) =
      .ok DictionaryChunk.V2.Fallback.Examples.slots :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Oracle.scan c tail

/-- The header-inclusive budgets are tight for the compressed-ID variant. -/
theorem limits_refused (tail : List UInt8) :
    let run := fun cap => scanColumn limits cap (source true tail) 97 ⟨"x", .optional⟩ 8 (column true)
    run ⟨92, 89⟩ = .error .storedLimit ∧ run ⟨93, 88⟩ = .error .expandedLimit :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Oracle.limits_refused tail

/-- The declared data offset is inside the span but misses the header by one byte. -/
theorem wrong_offset (tail : List UInt8) :
    scanColumn limits ⟨93, 89⟩ (source true tail) 97 ⟨"x", .optional⟩ 8
      { column true with dataPageOffset := 29 } = .error (.column .dataOffset) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Oracle.wrong_offset tail

/-- An understated expanded declaration fits the budget but fails accounting. -/
theorem wrong_total (tail : List UInt8) :
    scanColumn limits ⟨93, 89⟩ (source true tail) 97 ⟨"x", .optional⟩ 8
      { column true with totalUncompressedSize := 88 } = .error .expandedSize :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Oracle.wrong_total tail

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Scanner.Examples
