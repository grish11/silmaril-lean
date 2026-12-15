module

public import Silmaril.Prelude.Unicode.Defs
public import Silmaril.Prelude.Blob.Algebra.Thms
public import Init.Data.String.Decode
import Init.Data.String.Basic
import Init.Data.String.Length
import Silmaril.Proofs.Prelude.Unicode.Scalars
import Silmaril.Proofs.Prelude.Unicode.Text

/-! # Scalar boundaries, byte lengths and plain list images -/

@[expose] public section
namespace Silmaril.Blob

theorem char_width : width Char = 4 := rfl

theorem char_bytes (c : Char) : bytes c = bytes c.val := rfl

theorem char_list_length (cs : List Char) : byteLength cs = cs.length * 4 := rfl

theorem char_list_bytes (cs : List Char) : bytes cs = bytes (cs.map UTF32.mk) := by
  change concatBytes (cs.map bytes) = concatBytes ((cs.map UTF32.mk).map bytes)
  rw [List.map_map]
  rfl

theorem utf8_size (c : UTF8) : (bytes c).size = c.char.utf8Size :=
  Proofs.Prelude.Unicode.utf8_size c

instance : DynSized UTF8 where
  byteLength c := c.char.utf8Size
  inhabitedImage := DynSized.ofBytes.inhabitedImage
  size_eq h := (DynSized.ofBytes.size_eq h).trans (utf8_size _)

theorem utf8_length (c : UTF8) : 1 ≤ byteLength c ∧ byteLength c ≤ 4 :=
  ⟨c.char.utf8Size_pos, c.char.utf8Size_le_four⟩

theorem utf8_length_four_iff (c : UTF8) : byteLength c = 4 ↔ 0xFFFF < c.char.toNat :=
  Char.utf8Size_eq_four_iff

/-- Exact correspondence with Lean's scalar reader, independent of the suffix. -/
theorem utf8_validPrefix_iff {b : ByteArray} {n : Nat} :
    ValidPrefix UTF8 b n ↔ ∃ c, b.utf8DecodeChar? 0 = some c ∧ c.utf8Size = n :=
  Proofs.Prelude.Unicode.utf8_prefix

instance : PrefixFree UTF8 := Proofs.Prelude.Unicode.utf8_free

theorem UTF16.size (x : UTF16) :
    (bytes x).size = if x.char.toNat < 0x10000 then 2 else 4 :=
  Proofs.Prelude.Unicode.utf16_size x

instance : DynSized UTF16 where
  byteLength x := if x.char.toNat < 0x10000 then 2 else 4
  inhabitedImage := DynSized.ofBytes.inhabitedImage
  size_eq h := (DynSized.ofBytes.size_eq h).trans (UTF16.size _)

theorem UTF16.length_pos (x : UTF16) : 0 < byteLength x := by
  change 0 < if x.char.toNat < 0x10000 then 2 else 4
  split <;> decide

instance : PrefixFree UTF16 := Proofs.Prelude.Unicode.utf16_free

theorem UTF32.width_eq : width UTF32 = 4 := rfl

theorem UTF16BE.size (x : UTF16BE) :
    (bytes x).size = if x.char.toNat < 0x10000 then 2 else 4 :=
  Proofs.Prelude.Unicode.utf16be_size x

instance : DynSized UTF16BE where
  byteLength x := if x.char.toNat < 0x10000 then 2 else 4
  inhabitedImage := DynSized.ofBytes.inhabitedImage
  size_eq h := (DynSized.ofBytes.size_eq h).trans (UTF16BE.size _)

theorem UTF16BE.length_pos (x : UTF16BE) : 0 < byteLength x := by
  change 0 < if x.char.toNat < 0x10000 then 2 else 4
  split <;> decide

instance : PrefixFree UTF16BE := Proofs.Prelude.Unicode.utf16be_free

theorem UTF32BE.width_eq : width UTF32BE = 4 := rfl

-- Only variable-width Unicode element types opt in. Char and both UTF-32 orders use packed
-- list instances inferred from Sized, including its existing Bytes provider.
instance : Image (List UTF8) := uniqueListImage UTF8
instance : Bytes (List UTF8) := uniqueListBytes UTF8 (fun c => (utf8_size c).symm ▸ c.char.utf8Size_pos)
instance : DynSized (List UTF8) := uniqueListDynSized UTF8 (fun c => c.char.utf8Size_pos)

instance : Image (List UTF16) := uniqueListImage UTF16
instance : Bytes (List UTF16) := uniqueListBytes UTF16 (fun x => (bytes_size x).symm ▸ x.length_pos)
instance : DynSized (List UTF16) := uniqueListDynSized UTF16 UTF16.length_pos

instance : Image (List UTF16BE) := uniqueListImage UTF16BE
instance : Bytes (List UTF16BE) := uniqueListBytes UTF16BE (fun x => (bytes_size x).symm ▸ x.length_pos)
instance : DynSized (List UTF16BE) := uniqueListDynSized UTF16BE UTF16BE.length_pos

-- Preserve the existing append and empty laws on character lists and the variable-width wrappers.
private theorem preservesSequence {C : Type} [Image C] [Bytes C] [Image (List C)] [Bytes (List C)]
    (enc : ∀ xs : List C, bytes xs = sequenceBytes xs) : PreservesAppend (List C) := by
  refine ⟨fun xs ys => ?_⟩
  change ofBytes (bytes (xs ++ ys)) = append (ofBytes (bytes xs)) (ofBytes (bytes ys))
  rw [append_ofBytes, enc, enc, enc, Proofs.Prelude.Unicode.sequence_append]

instance : PreservesAppend (List Char) := preservesSequence (fun _ => rfl)
instance : PreservesEmpty (List Char) := ⟨rfl⟩
instance : PreservesAppend (List UTF8) := preservesSequence (fun _ => rfl)
instance : PreservesAppend (List UTF16) := preservesSequence (fun _ => rfl)
instance : PreservesAppend (List UTF16BE) := preservesSequence (fun _ => rfl)
instance : PreservesEmpty (List UTF8) := ⟨rfl⟩
instance : PreservesEmpty (List UTF16) := ⟨rfl⟩
instance : PreservesEmpty (List UTF16BE) := ⟨rfl⟩

theorem utf8_bytes_eq (cs : List Char) : bytes (cs.map UTF8.mk) = (String.ofList cs).toUTF8 :=
  Proofs.Prelude.Unicode.utf8_text cs

theorem utf8_list_image_iff (cs : List Char) (s : String) :
    IsImage (cs.map UTF8.mk) (toBlob s) ↔ String.ofList cs = s := by
  rw [IsImage, (Bytes.spec (cs.map UTF8.mk)).iff_eq, utf8_bytes_eq]
  exact ofBytes_inj.trans (String.toByteArray_inj.trans eq_comm)

theorem utf8_list_valid (s : String) : Valid (List UTF8) (toBlob s) :=
  Valid.of_image ((utf8_list_image_iff s.toList s).2 String.ofList_toList)

theorem utf8_prefix (s : String) (h : s ≠ "") : ∃ n, UniquePrefix UTF8 s n := by
  obtain ⟨c, cs, eq⟩ := List.exists_cons_of_ne_nil (fun e => h (String.toList_eq_nil_iff.1 e))
  have enc : bytes ((c :: cs).map UTF8.mk) = s.toUTF8 := by rw [utf8_bytes_eq, ← eq, String.ofList_toList]
  exact ⟨_, (uniquePrefix_sequenceBytes (UTF8.mk c) (cs.map UTF8.mk)).transfer (congrArg ofBytes enc)⟩

theorem utf8_mul_eq_append (s t : String) : s * t = s ++ t := rfl
theorem utf8_one_eq_empty : (1 : String) = ∅ := rfl

theorem utf8_append (s t : String) : bytes (s ++ t) = bytes s ++ bytes t :=
  String.toByteArray_append

instance : PreservesAppend String where
  map_append s t := (congrArg ofBytes (utf8_append s t)).trans (append_ofBytes _ _).symm

instance : PreservesMul String := ⟨map_append⟩
instance : PreservesEmpty String := ⟨rfl⟩
instance : PreservesOne String := ⟨rfl⟩

namespace EncodedString

variable {C : Type} {wrap : Char → C}

theorem mul_eq_append (s t : EncodedString wrap) : s * t = s ++ t := rfl
theorem one_eq_empty : (1 : EncodedString wrap) = ∅ := rfl

variable [Image C] [Bytes C]

theorem bytes_append (s t : EncodedString wrap) : bytes (s ++ t) = bytes s ++ bytes t :=
  Proofs.Prelude.Unicode.text_append s t

theorem bytes_empty : bytes (∅ : EncodedString wrap) = ByteArray.empty := rfl

instance : PreservesAppend (EncodedString wrap) where
  map_append s t := (congrArg ofBytes (bytes_append s t)).trans (append_ofBytes _ _).symm

instance : PreservesMul (EncodedString wrap) := ⟨map_append⟩
instance : PreservesEmpty (EncodedString wrap) := ⟨rfl⟩
instance : PreservesOne (EncodedString wrap) := ⟨rfl⟩

theorem size [DynSized C] (s : EncodedString wrap) :
    (bytes s).size = (s.scalars.map byteLength).sum :=
  Proofs.Prelude.Unicode.sequence_size s.scalars

instance [DynSized C] : DynSized (EncodedString wrap) where
  byteLength s := (s.scalars.map byteLength).sum
  inhabitedImage := DynSized.ofBytes.inhabitedImage
  size_eq h := (DynSized.ofBytes.size_eq h).trans (size _)

/-- A fixed scalar width gives a variable text length, including zero for empty text. -/
theorem length_fixed [Sized C] (s : EncodedString wrap) :
    byteLength s = s.text.length * width C := by
  rw [← bytes_size, show bytes s = bytes s.scalars from rfl, bytes_size]
  change (s.text.toList.map wrap).length * _ = _
  rw [List.length_map, String.length_toList]

theorem «prefix» [PrefixFree C] (s : EncodedString wrap) (h : s.text ≠ "") :
    ∃ n, UniquePrefix C s n :=
  Proofs.Prelude.Unicode.text_prefix s h

end EncodedString

theorem UTF16LEString.bytes_eq (s : UTF16LEString) : bytes s = bytes s.scalars := rfl

theorem UTF16.prefix (s : String) (h : s ≠ "") :
    ∃ n, UniquePrefix UTF16 (s.toList.map UTF16.mk) n := by
  obtain ⟨n, hn⟩ := EncodedString.prefix (⟨s⟩ : UTF16LEString) h
  exact ⟨n, hn.transfer rfl⟩

theorem UTF16BEString.bytes_eq (s : UTF16BEString) : bytes s = bytes s.scalars := rfl

theorem UTF16BE.prefix (s : String) (h : s ≠ "") :
    ∃ n, UniquePrefix UTF16BE (s.toList.map UTF16BE.mk) n := by
  obtain ⟨n, hn⟩ := EncodedString.prefix (⟨s⟩ : UTF16BEString) h
  exact ⟨n, hn.transfer rfl⟩

theorem UTF32LEString.bytes_eq (s : UTF32LEString) : bytes s = bytes s.scalars := rfl

theorem UTF32.prefix (s : String) (h : s ≠ "") :
    UniquePrefix UTF32 (s.toList.map UTF32.mk) 4 := by
  obtain ⟨n, hn⟩ := EncodedString.prefix (⟨s⟩ : UTF32LEString) h
  rw [hn.toValidPrefix.eq_width] at hn
  exact hn.transfer rfl

theorem UTF32BEString.bytes_eq (s : UTF32BEString) : bytes s = bytes s.scalars := rfl

theorem UTF32BE.prefix (s : String) (h : s ≠ "") :
    UniquePrefix UTF32BE (s.toList.map UTF32BE.mk) 4 := by
  obtain ⟨n, hn⟩ := EncodedString.prefix (⟨s⟩ : UTF32BEString) h
  rw [hn.toValidPrefix.eq_width] at hn
  exact hn.transfer rfl

end Silmaril.Blob
