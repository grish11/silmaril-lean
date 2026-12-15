module

public import Silmaril.Formats.Parquet.DeltaByteArray.Defs

@[expose] public section

namespace Silmaril.Formats.Parquet.DeltaByteArray

/-- Two complete INT32 delta streams followed by precisely the concatenated
suffix bytes. The outer cap includes the entire slice. The nested cap
includes the suffix lengths and their payload. Both counts exclude nulls. -/
structure Streams (l : Limits) (n : Nat) (raw : List UInt8)
    (p k : DeltaBinaryPacked.Stream) (suffixes : List Bytes) : Prop where
  bytes : raw = p.wire ++ (k.wire ++ suffixes.flatMap Bytes.toList)
  outer : raw.length ≤ l.prefixes.bytes
  inner : (k.wire ++ suffixes.flatMap Bytes.toList).length ≤ l.suffixes.lengths.bytes
  prefixes : p.Valid .int32 l.prefixes n
  lengths : k.Valid .int32 l.suffixes.lengths n
  assembled : DeltaLengthByteArray.Assembled l.suffixes (k.reconstruct .int32)
    (suffixes.flatMap Bytes.toList) suffixes

/-- Each scalar slice starts with an empty predecessor and a fresh
reconstruction budget. Prefix bounds therefore force the first prefix to zero. -/
def Wire (l : Limits) (n : Nat) (raw : List UInt8) (values : List Bytes) : Prop :=
  ∃ p k suffixes, Streams l n raw p k suffixes ∧
    Reconstruction l.valueBytes l.decodedBytes .empty (p.reconstruct .int32) suffixes values

end Silmaril.Formats.Parquet.DeltaByteArray
