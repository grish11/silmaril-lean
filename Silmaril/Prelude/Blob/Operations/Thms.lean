module

public import Silmaril.Prelude.Blob.Operations.Defs
public import Silmaril.Prelude.Blob.Thms
import Init.Data.ByteArray.Lemmas

/-! # Laws for abstract byte strings -/

public section

namespace Silmaril.Blob

@[simp] theorem length_ofBytes (b : ByteArray) : length (ofBytes b) = b.size := by
  simp [length, ofBytes]

@[simp] theorem length_zero (n : Nat) : length (zero n) = n := by
  simp [zero, zeros, ByteArray.size]

@[simp] theorem length_append (a b : Blob) : length (append a b) = length a + length b := by
  simp [append, length, ofBytes]

@[simp] theorem append_ofBytes (a b : ByteArray) :
    append (ofBytes a) (ofBytes b) = ofBytes (a ++ b) := by
  simp [append, ofBytes]

theorem length_eq_zero_iff (b : Blob) : length b = 0 ↔ b = zero 0 := by
  rw [length, ByteArray.size_eq_zero_iff]
  exact ⟨fun h => Erased.out_inj (h.trans (Erased.out_mk _).symm),
    fun h => h ▸ Erased.out_mk _⟩

@[simp] theorem append_zero (m n : Nat) : append (zero m) (zero n) = zero (m + n) := by
  simp [zero, zeros, append_ofBytes, ofBytes, ByteArray.ext_iff]

@[simp] theorem concat_nil : concat [] = ofBytes ByteArray.empty := rfl

@[simp] theorem concat_cons (a : Blob) (bs : List Blob) :
    concat (a :: bs) = append a (concat bs) := by
  simp [concat, concatBytes, append, ofBytes]

@[simp] theorem concat_ofBytes (bs : List ByteArray) :
    concat (bs.map ofBytes) = ofBytes (concatBytes bs) := by
  induction bs <;> simp_all [concatBytes]

@[simp] theorem length_concat (bs : List Blob) : length (concat bs) = (bs.map length).sum := by
  induction bs <;> simp_all

universe u v
variable {S : Type u} {T : Type v} [Image S] [Image T] {s : S} {n m : Nat}

theorem concat_toBlob_eq_ofBytes [Bytes S] [BlobLike S] (xs : List S) :
    concat (xs.map toBlob) = ofBytes (concatBytes (xs.map bytes)) := by
  rw [← concat_ofBytes, List.map_map]
  exact congrArg concat (List.map_congr_left fun s _ => toBlob_eq_ofBytes s)

theorem HasLen.unique (h : HasLen s n) (k : HasLen s m) : n = m :=
  let ⟨_, hv⟩ := h.inhabited.exists_image
  (h.length_eq hv).symm.trans (k.length_eq hv)

theorem hasLen_iff {b : Blob} (h : CanonImage s b) : HasLen s n ↔ length b = n :=
  ⟨fun k => k.length_eq h.mem, fun e =>
    ⟨h.isCanon.toHasImage, fun hv => (congrArg length (h.only hv)).trans e⟩⟩

theorem hasLen_iff_length [BlobLike S] : HasLen s n ↔ length (toBlob s) = n :=
  hasLen_iff (Silmaril.Canon.image s)

theorem valEq_iff_toBlob_eq [BlobLike S] [BlobLike T] (a : S) (b : T) :
    ValEq a b ↔ toBlob a = toBlob b := valEq_iff_canon_eq

end Silmaril.Blob
