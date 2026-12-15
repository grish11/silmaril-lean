module

public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.ExampleBytes
public import Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Thms
import Silmaril.Proofs.Formats.Parquet.FlatScan.Snappy.V2.Oracle

public section

namespace Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Examples

open DictionaryChunk.V2.Snappy (Data)

/-- Two original PyArrow pages at the exact chunk byte caps. -/
theorem chunk (tail : List UInt8) :
    (∃ i j : Data, ColumnWire limits pages (source tail) 77 ⟨"x", .optional⟩ 12 column.metadata ⟨4, 77⟩ [i, j] ∧
      Declared column.metadata [i, j] ∧ i.compressed = true ∧ j.compressed = false ∧
      storedBytes [i, j] = 73 ∧ expandedBytes [i, j] = 92 ∧ i.slots ++ j.slots = slots) ∧
    ∃ v, scanColumn limits pages 73 92 (source tail) 77 ⟨"x", .optional⟩ 12 column = .ok v ∧
      v.cells.toList = slots :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.Oracle.chunk tail

/-- One byte short on either cap or the expanded total, or missing the used RLE tag. -/
theorem boundaries (tail : List UInt8) :
    let run := fun stored expanded m =>
      scanColumn limits pages stored expanded (source tail) 77 ⟨"x", .optional⟩ 12 { column with metadata := m }
    run 72 92 column.metadata = .error .storedLimit ∧
      run 73 91 column.metadata = .error .expandedLimit ∧
      run 73 92 { column.metadata with totalUncompressedSize := 91 } = .error .expandedSize ∧
      run 73 92 { column.metadata with encodings := [0] } = .error .declarations :=
  Proofs.Formats.Parquet.FlatScan.Snappy.V2.Oracle.boundaries tail

end Silmaril.Formats.Parquet.FlatScan.Snappy.V2.Examples
