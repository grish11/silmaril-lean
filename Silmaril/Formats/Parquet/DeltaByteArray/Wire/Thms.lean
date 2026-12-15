module

public import Silmaril.Formats.Parquet.DeltaByteArray.Wire.Defs
public import Silmaril.Formats.Parquet.DeltaByteArray.Thms
import Silmaril.Proofs.Formats.Parquet.DeltaByteArray.Wire

public section

namespace Silmaril.Formats.Parquet.DeltaByteArray

variable {l : Limits} {n : Nat} {s : Bytes} {p k : DeltaBinaryPacked.Stream}
  {suffixes values : List Bytes}

/-- An empty predecessor forces the first prefix to zero, even after leading nulls. -/
theorem first_zero {limit budget : Nat} {ps : List Int32}
    (h : Reconstruction limit budget .empty ps suffixes values) : ps.headD 0 = 0 :=
  Proofs.Formats.Parquet.DeltaByteArray.Wire.first_zero h

/-- A null spends no prefix, suffix, or reconstruction budget and retains
the previous present value. -/
theorem skip_null {limit budget : Nat} {prev : Bytes} {ps : List Int32} {xs : List (Option Bytes)} :
    Reconstruction limit budget prev ps suffixes ((none :: xs).filterMap id) ↔
      Reconstruction limit budget prev ps suffixes (xs.filterMap id) := Iff.rfl

/-- Even a present empty value takes one pair and becomes the predecessor. -/
theorem take_present {limit budget : Nat} {prev v : Bytes} {ps : List Int32} {xs : List (Option Bytes)} :
    Reconstruction limit budget prev ps suffixes ((some v :: xs).filterMap id) ↔
      ∃ p rest suffix tail, ps = p :: rest ∧ suffixes = suffix :: tail ∧
        Joined limit budget prev p suffix v ∧
        Reconstruction limit (budget - v.length) v rest tail (xs.filterMap id) := by
  constructor
  · intro h; cases h with | next joined rest => exact ⟨_, _, _, _, rfl, rfl, joined, rest⟩
  · rintro ⟨_, _, _, _, rfl, rfl, joined, rest⟩; exact .next joined rest

/-- Both prefix parsers return their exact remainders. Only reconstruction remains. -/
theorem streams_read (w : Streams l n s.toList p k suffixes) :
    let rest := k.wire ++ suffixes.flatMap Bytes.toList
    DeltaBinaryPacked.parsePrefix .int32 l.prefixes n s = .ok (p, rest) ∧
      DeltaBinaryPacked.parsePrefix .int32 l.suffixes.lengths n (.ofList rest) =
        .ok (k, suffixes.flatMap Bytes.toList) ∧
      decode l n s = reconstruct l (p.reconstruct .int32) suffixes :=
  Proofs.Formats.Parquet.DeltaByteArray.Wire.streams_read w

/-- The bounded scalar decoder recognizes precisely this independent stream and reconstruction relation. -/
theorem decode_iff :
    decode l n s = .ok values ↔ DeltaByteArray.Wire l n s.toList values :=
  Proofs.Formats.Parquet.DeltaByteArray.Wire.decode_iff

/-- Extra bytes within all three byte caps fail at the suffix boundary. -/
theorem trailing (w : Streams l n s.toList p k suffixes) (extra : List UInt8) (ne : extra ≠ [])
    (outer : s.length + extra.length ≤ l.prefixes.bytes)
    (inner : (k.wire ++ suffixes.flatMap Bytes.toList).length + extra.length ≤ l.suffixes.lengths.bytes)
    (payload : (suffixes.flatMap Bytes.toList).length + extra.length ≤ l.suffixes.payloadBytes) :
    decode l n (.ofList (s.toList ++ extra)) = .error (.suffixStream .trailingBytes) :=
  Proofs.Formats.Parquet.DeltaByteArray.Wire.trailing w extra ne outer inner payload

end Silmaril.Formats.Parquet.DeltaByteArray
