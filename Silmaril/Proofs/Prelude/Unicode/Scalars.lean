module

public import Silmaril.Prelude.Unicode.Defs
public import Init.Data.String.Decode
import Init.Data.ByteArray.Lemmas
import Init.Data.UInt.Lemmas

public section

namespace Silmaril.Proofs.Prelude.Unicode

open Blob

theorem utf8_size (c : UTF8) : (bytes c).size = c.char.utf8Size := by
  change [c.char].utf8Encode.size = _
  simp [List.utf8Encode_singleton]

theorem utf8_prefix {b : ByteArray} {n : Nat} :
    ValidPrefix UTF8 b n ↔ ∃ c, b.utf8DecodeChar? 0 = some c ∧ c.utf8Size = n := by
  constructor
  · intro h
    obtain ⟨c, r, rfl, len⟩ := validPrefix_iff_bytes_append.1 h
    exact ⟨c.char, List.utf8DecodeChar?_utf8Encode_singleton_append, (utf8_size c).symm.trans len⟩
  · rintro ⟨c, dec, rfl⟩
    have e : bytes (UTF8.mk c) = b.extract 0 c.utf8Size :=
      List.utf8Encode_singleton.trans (String.toByteArray_utf8EncodeChar_of_utf8DecodeChar?_eq_some dec)
    have := congrArg ByteArray.size e
    simp only [utf8_size, ByteArray.size_extract] at this
    exact validPrefix_byteArray_iff.2 ⟨by omega, e ▸ Valid.of_image (Bytes.spec (UTF8.mk c)).mem⟩

theorem utf8_free : PrefixFree UTF8 := by
  constructor
  intro b m n h k
  obtain ⟨c, hc, rfl⟩ := utf8_prefix.1 h
  obtain ⟨d, hd, rfl⟩ := utf8_prefix.1 k
  rw [Option.some.inj (hc.symm.trans hd)]

theorem utf8_text (cs : List Char) : sequenceBytes (cs.map UTF8.mk) = (String.ofList cs).toUTF8 := by
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change [c].utf8Encode ++ sequenceBytes (cs.map UTF8.mk) = _
    rw [ih, ← List.utf8Encode_cons]

private def unit (big : Bool) : UInt16 → ByteArray :=
  if big then UTF16BE.unitBytes else uint16Bytes

private theorem unit_size (big : Bool) (u : UInt16) : (unit big u).size = 2 := by
  cases big <;> rfl

private theorem size16 (big : Bool) (c : Char) :
    (UTF16.encodeWith (unit big) c).size = if c.toNat < 0x10000 then 2 else 4 := by
  dsimp only [UTF16.encodeWith]
  split <;> simp [unit_size]

theorem utf16_size (x : UTF16) :
    (bytes x).size = if x.char.toNat < 0x10000 then 2 else 4 :=
  size16 false x.char

theorem utf16be_size (x : UTF16BE) :
    (bytes x).size = if x.char.toNat < 0x10000 then 2 else 4 :=
  size16 true x.char

-- The high byte of the first unit distinguishes a high surrogate from a BMP scalar.
private def high (big : Bool) (b : ByteArray) : Nat :=
  ((b.extract 0 2).data[if big then 0 else 1]?.getD 0).toNat

private theorem high_unit (big : Bool) (u : UInt16) (tail : ByteArray) :
    high big (unit big u ++ tail) = u.toNat / 256 := by
  unfold high
  rw [ByteArray.extract_append_eq_left (unit_size big u).symm]
  have hi : (u >>> 8).toUInt8.toNat = u.toNat / 256 := by
    simp [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have := u.toNat_lt
    omega
  cases big <;> exact hi

private theorem utf16_prefix {S : Type} [Blob.Image S] [Bytes S]
    (big : Bool) (scalar : S → Char) (enc : ∀ x, bytes x = UTF16.encodeWith (unit big) (scalar x))
    {b : ByteArray} {n : Nat} (h : ValidPrefix S b n) :
    n = if 0xD8 ≤ high big b ∧ high big b < 0xDC then 4 else 2 := by
  obtain ⟨x, r, rfl, rfl⟩ := validPrefix_iff_bytes_append.1 h
  rw [enc, size16]
  have valid : (scalar x).toNat < 0xD800 ∨
      (0xDFFF < (scalar x).toNat ∧ (scalar x).toNat < 0x110000) := (scalar x).valid
  by_cases bmp : (scalar x).toNat < 0x10000
  · simp [UTF16.encodeWith, bmp, high_unit]
    omega
  · simp [UTF16.encodeWith, bmp, ByteArray.append_assoc, high_unit, UInt16.toNat_ofNat]
    omega

theorem utf16_free : PrefixFree UTF16 :=
  ⟨fun h k => (utf16_prefix false UTF16.char (fun _ => rfl) h).trans
    (utf16_prefix false UTF16.char (fun _ => rfl) k).symm⟩

theorem utf16be_free : PrefixFree UTF16BE :=
  ⟨fun h k => (utf16_prefix true UTF16BE.char (fun _ => rfl) h).trans
    (utf16_prefix true UTF16BE.char (fun _ => rfl) k).symm⟩

end Silmaril.Proofs.Prelude.Unicode
