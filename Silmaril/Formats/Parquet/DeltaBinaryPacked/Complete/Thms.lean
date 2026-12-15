module

public import Silmaril.Formats.Parquet.DeltaBinaryPacked.Thms
import Silmaril.Proofs.Formats.Parquet.DeltaBinaryPacked.Complete

public section

namespace Silmaril.Formats.Parquet.DeltaBinaryPacked

variable {p : Physical} {l : Limits} {n : Nat} {s : Bytes} {x : Stream} {rest : List UInt8}

/-- The byte cap includes the untouched suffix. An unused final width byte
need not fit the physical width and consumes no miniblock payload. -/
theorem parsePrefix_iff :
    parsePrefix p l n s = .ok (x, rest) ↔
      s.length ≤ l.bytes ∧ s.toList = x.wire ++ rest ∧ x.Valid p l n :=
  ⟨parsePrefix_sound, fun h =>
    Proofs.Formats.Parquet.DeltaBinaryPacked.Complete.parsePrefix_complete h.1 h.2.1 h.2.2⟩

theorem parse_wire_iff :
    parse p l n s = .ok x ↔ s.length ≤ l.bytes ∧ s.toList = x.wire ∧ x.Valid p l n := by
  rw [parse_ok_iff, parsePrefix_iff, List.append_nil]

/-- Exact bounded original bytes recover the signed, wrapping reconstruction. -/
theorem decode_complete (size : s.length ≤ l.bytes) (bytes : s.toList = x.wire) (valid : x.Valid p l n) :
    decode p l n s = .ok (x.reconstruct p) := by
  rw [decode, parse_wire_iff.mpr ⟨size, bytes, valid⟩]; rfl

theorem parse_trailing {b : UInt8} (size : s.length ≤ l.bytes) (bytes : s.toList = x.wire ++ b :: rest)
    (valid : x.Valid p l n) : parse p l n s = .error .trailingBytes := by
  rw [parse, parsePrefix_iff.mpr ⟨size, bytes, valid⟩]; rfl

end Silmaril.Formats.Parquet.DeltaBinaryPacked
