module

public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.ExampleBytes
public import Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Thms
import Silmaril.Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Oracle

public section

namespace Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Examples

/-- The original PyArrow chunk (`false`) and compressed-ID variant
(`true`) expand to 89 header-inclusive bytes and the same eight slots.
The footer or other trailing bytes are arbitrary. -/
theorem chunk (c : Bool) (tail : List UInt8) :
    let s := source c tail
    let m := column c
    ∃ (d : Dictionary) (i p : Data),
      ColumnWire limits s (stop c) ⟨"x", .optional⟩ 8 m ⟨4, stop c⟩ d [i, p] ∧
      i.tag = 8 ∧ i.compressed = c ∧ p.tag = 0 ∧ p.compressed = false ∧
      Page.readChunk limits.page s ⟨4, stop c⟩ = .ok [d.frame, i.frame, p.frame] ∧
      Snapshot.FlatInt32Dictionary.V2.Layout.Accounted m [d.frame, i.frame, p.frame] ∧
      storedBytes s d [i, p] = stop c - 4 ∧ expandedBytes d [i, p] = 89 ∧
      Date.Leaf.Dictionary.Snappy.readEntries { toLimits := limits } s d.frame = .ok [7, -4] ∧
      ([i.page .optional, p.page .optional].mapM (Internal.decodePage limits s (some d))).map List.flatten =
        .ok V2.Fallback.Examples.slots ∧
      DictionaryChunk.scanColumn limits s (stop c) ⟨"x", .optional⟩ 8 m = .error .columnCodec :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Oracle.chunk c tail

/-- Even when the ten stored dictionary bytes fit, a seven-byte
expanded budget refuses the eight-byte dictionary. -/
theorem dictionary_limit (c : Bool) (tail : List UInt8) :
    ∃ f fs, Page.readChunk limits.page (source c tail) ⟨4, stop c⟩ = .ok (f :: fs) ∧
      f.value.compressedSize = 10 ∧ f.value.uncompressedSize = 8 ∧
      Date.Leaf.Dictionary.Snappy.readEntries
        { toLimits := { limits with scalar := { limits.scalar with uncompressedBytes := 7 } } }
        (source c tail) f = .error (.payload .outputLimit) :=
  Proofs.Formats.Parquet.DictionaryChunk.V2.Snappy.Oracle.dictionary_limit c tail

end Silmaril.Formats.Parquet.DictionaryChunk.V2.Snappy.Examples
