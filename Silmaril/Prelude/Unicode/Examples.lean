module

import Silmaril.Prelude.Unicode.Thms
meta import Silmaril.Prelude.Unicode.Thms

/-! Scalar boundaries, including malformed lookahead and supplementary text. -/

namespace Silmaril.Blob

example : UniquePrefixes Char := inferInstance
example : UniquePrefixes UTF8 := inferInstance
example : UniquePrefixes UTF16 := inferInstance
example : UniquePrefixes UTF32 := inferInstance

example (s : String) (h : s ≠ "") : ∃ n, UniquePrefix UTF8 s n := utf8_prefix s h
example (s : String) (h : s ≠ "") : ∃ n, UniquePrefix UTF16 (s.toList.map UTF16.mk) n :=
  UTF16.prefix s h
example (s : String) (h : s ≠ "") : UniquePrefix UTF32 (s.toList.map UTF32.mk) 4 :=
  UTF32.prefix s h

example (cs : List Char) : Framed .unique (cs.map UTF8.mk) (String.ofList cs).toUTF8 :=
  utf8_bytes_eq cs ▸ uniqueListImage_iff.1 (Bytes.spec (cs.map UTF8.mk)).mem

example (xs : List UTF16) : Framed .unique xs (bytes xs) :=
  uniqueListImage_iff.1 (Bytes.spec xs).mem

example (xs : List UTF32) : Framed .unique xs (bytes xs) :=
  (framed_iff_list_image (by decide)).2 (Bytes.spec xs).mem

private theorem no_empty {S : Type} [Image S] [DynSized S] (pos : ∀ x : S, 0 < byteLength x) :
    ¬ ∃ n, ValidPrefix S ByteArray.empty n := by
  rintro ⟨n, h⟩
  obtain ⟨x, rfl⟩ := (sizeSupport_iff n).1 h.sizeSupport
  exact Nat.not_lt_of_ge h.bound (pos x)

example : ¬ ∃ n, ValidPrefix UTF8 ByteArray.empty n := no_empty fun x => x.char.utf8Size_pos
example : ¬ ∃ n, ValidPrefix UTF16 ByteArray.empty n := no_empty UTF16.length_pos
example : ¬ ∃ n, ValidPrefix UTF32 ByteArray.empty n := no_empty fun _ => Nat.zero_lt_succ 3

private theorem no_utf8 {b : ByteArray} (bad : b.utf8DecodeChar? 0 = none) :
    ¬ ∃ n, ValidPrefix UTF8 b n := by
  rintro ⟨_, h⟩
  obtain ⟨_, dec, _⟩ := utf8_validPrefix_iff.1 h
  simp [bad] at dec

-- Overlong NUL, a surrogate, a truncated supplementary scalar, and a value above U+10FFFF.
example : ¬ ∃ n, ValidPrefix UTF8 [0xc0, 0x80].toByteArray n := no_utf8 (by decide +kernel)
example : ¬ ∃ n, ValidPrefix UTF8 [0xed, 0xa0, 0x80].toByteArray n := no_utf8 (by decide +kernel)
example : ¬ ∃ n, ValidPrefix UTF8 [0xf0, 0x90, 0x80].toByteArray n := no_utf8 (by decide +kernel)
example : ¬ ∃ n, ValidPrefix UTF8 [0xf4, 0x90, 0x80, 0x80].toByteArray n :=
  no_utf8 (by decide +kernel)

-- A correct prefix followed by an invalid byte is still a correct prefix.
example : UniquePrefix UTF8 [0, 0xff].toByteArray 1 :=
  (utf8_validPrefix_iff.2 ⟨Char.ofNat 0, by decide +kernel, by decide⟩).unique

private def edges : List Char :=
  [0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xfeff, 0xffff, 0x10000, 0x10ffff].map Char.ofNat

#guard byteLength edges == 44
#guard (edges.map UTF8.mk).map byteLength == [1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4]
#guard (edges.map UTF16.mk).map byteLength == [2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4]
#guard byteLength (edges.map UTF32.mk) == 44
#guard bytes edges == bytes (edges.map UTF32.mk)
#guard bytes (edges.map UTF8.mk) == (String.ofList edges).toUTF8
#guard bytes ([] : List Char) == ByteArray.empty && bytes ([] : List UTF16) == ByteArray.empty &&
  bytes ([] : List UTF32) == ByteArray.empty

private def sample : List Char := [0, 0x10000, 0x10ffff].map Char.ofNat
#guard bytes (sample.map UTF8.mk) == [0, 0xf0, 0x90, 0x80, 0x80, 0xf4, 0x8f, 0xbf, 0xbf].toByteArray
#guard bytes (sample.map UTF16.mk) == [0, 0, 0, 0xd8, 0, 0xdc, 0xff, 0xdb, 0xff, 0xdf].toByteArray
#guard bytes (sample.map UTF32.mk) == [0, 0, 0, 0, 0, 0, 1, 0, 0xff, 0xff, 0x10, 0].toByteArray
#guard bytes [UTF16.mk (Char.ofNat 0xfeff)] == [0xff, 0xfe].toByteArray

example : UniquePrefixes UTF16BE := inferInstance
example : UniquePrefixes UTF32BE := inferInstance
example : ¬ ∃ n, ValidPrefix UTF16BE ByteArray.empty n := no_empty UTF16BE.length_pos
example : ¬ ∃ n, ValidPrefix UTF32BE ByteArray.empty n := no_empty fun _ => Nat.zero_lt_succ 3

example (xs : List UTF16BE) : Framed .unique xs (bytes xs) :=
  uniqueListImage_iff.1 (Bytes.spec xs).mem

example (xs : List UTF32BE) : Framed .unique xs (bytes xs) :=
  (framed_iff_list_image (by decide)).2 (Bytes.spec xs).mem

example (s : UTF16BEString) (h : s.text ≠ "") : ∃ n, UniquePrefix UTF16BE s n :=
  EncodedString.prefix s h

example (s : UTF32BEString) : byteLength s = s.text.length * 4 :=
  EncodedString.length_fixed s

example (s : UTF32LEString) : byteLength s = s.text.length * 4 :=
  EncodedString.length_fixed s

example (s : UTF16BEString) : Valid (List UTF16BE) (toBlob s) :=
  Valid.of_image (Bytes.spec s.scalars).mem

example (s : UTF32BEString) : Valid (List UTF32BE) (toBlob s) :=
  Valid.of_image (Bytes.spec s.scalars).mem

-- Use the coercion and preservation traits from the core directly.
example (s : String) : (s : Blob) = ofBytes s.toUTF8 := rfl
example (s : UTF16LEString) : (s : Blob) = (s.scalars : Blob) := rfl
example (s : UTF16BEString) : (s : Blob) = (s.scalars : Blob) := rfl
example (s : UTF32LEString) : (s : Blob) = (s.scalars : Blob) := rfl
example (s : UTF32BEString) : (s : Blob) = (s.scalars : Blob) := rfl

example (s t : String) : ((s ++ t : String) : Blob) = (s : Blob) ++ (t : Blob) :=
  coe_append s t
example (s t : String) : ((s * t : String) : Blob) = (s : Blob) * (t : Blob) :=
  coe_mul s t
example : ((∅ : String) : Blob) = empty := coe_empty
example : ((1 : String) : Blob) = 1 := coe_one
example (s t : UTF16BEString) : ((s * t : UTF16BEString) : Blob) = (s : Blob) * (t : Blob) :=
  coe_mul s t
example (s t : UTF32LEString) : ((s ++ t : UTF32LEString) : Blob) = (s : Blob) ++ (t : Blob) :=
  coe_append s t
example : ((∅ : UTF32BEString) : Blob) = empty := coe_empty
example : ((1 : UTF16LEString) : Blob) = 1 := coe_one
example : PreservesAppend (List UTF16BE) := inferInstance
example : PreservesEmpty (List Char) := inferInstance

example (xs : List UTF32BE) : byteLength xs = xs.length * 4 := by
  fail_if_success have : Sized UTF32BEString := inferInstance
  rfl

-- A BOM-shaped first scalar is ordinary data. Each surrogate unit changes
-- byte order independently. The high surrogate remains first.
private def marked : String := String.ofList (Char.ofNat 0xfeff :: sample)

#guard bytes (UTF16LEString.mk marked) ==
  [0xff, 0xfe, 0, 0, 0, 0xd8, 0, 0xdc, 0xff, 0xdb, 0xff, 0xdf].toByteArray
#guard bytes (UTF16BEString.mk marked) ==
  [0xfe, 0xff, 0, 0, 0xd8, 0, 0xdc, 0, 0xdb, 0xff, 0xdf, 0xff].toByteArray
#guard bytes (UTF32LEString.mk marked) ==
  [0xff, 0xfe, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0xff, 0xff, 0x10, 0].toByteArray
#guard bytes (UTF32BEString.mk marked) ==
  [0, 0, 0xfe, 0xff, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0x10, 0xff, 0xff].toByteArray
#guard byteLength (UTF16BEString.mk marked) == 12
#guard byteLength (UTF32BEString.mk marked) == 16
#guard byteLength (∅ : UTF32BEString) == 0 && bytes (1 : UTF16LEString) == ByteArray.empty
#guard bytes (UTF16BEString.mk "a" * UTF16BEString.mk "b") == [0, 97, 0, 98].toByteArray

end Silmaril.Blob
