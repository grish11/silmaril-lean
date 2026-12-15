module

public import Silmaril.Prelude.Blob.Concat.Defs
import Init.Data.ByteArray.Lemmas
import Init.Data.Vector.Lemmas

@[expose] public section
namespace Silmaril

namespace KBytes

theorem mul_eq_append (x y : KBytes) : x * y = x ++ y := rfl

instance : Blob.PreservesAppend KBytes := ⟨toBlob_append⟩
instance : Blob.PreservesMul KBytes := ⟨toBlob_append⟩
instance : Blob.PreservesEmpty KBytes := ⟨rfl⟩
instance : Blob.PreservesOne KBytes := ⟨rfl⟩

-- Rope shape depends on parenthesization. These laws use represented bytes.
theorem mul_assoc_equiv (a b c : KBytes) : (a * b) * c ≈ a * (b * c) :=
  List.append_assoc _ _ _
theorem one_mul_equiv (a : KBytes) : 1 * a ≈ a := rfl
theorem mul_one_equiv (a : KBytes) : a * 1 ≈ a := List.append_nil _

end KBytes

namespace Blob

theorem ofBytes_buffer_append (xs ys : List UInt8) :
    ofBytes (buffer (xs ++ ys)) = ofBytes (buffer xs) ++ ofBytes (buffer ys) := by
  apply out_inj
  simp only [out_append, out_ofBytes]
  exact ByteArray.ext (Array.ext' (ByteArray.toList_data_append (l := buffer xs) (l' := buffer ys)).symm)

instance : PreservesAppend ByteArray := ⟨fun x y => (append_ofBytes x y).symm⟩
instance : PreservesEmpty ByteArray := ⟨rfl⟩

instance : PreservesAppend (Array UInt8) where
  map_append x y := by
    change ofBytes ⟨x ++ y⟩ = append (ofBytes ⟨x⟩) (ofBytes ⟨y⟩)
    rw [append_ofBytes, ofBytes_inj, ByteArray.ext_iff, ByteArray.data_append]

instance : PreservesEmpty (Array UInt8) := ⟨rfl⟩

theorem concat_append_list (xs ys : List Blob) : concat (xs ++ ys) = concat xs ++ concat ys := by
  induction xs with
  | nil => exact (empty_append _).symm
  | cons x xs ih => rw [List.cons_append, concat_cons, concat_cons, ih]; exact (append_assoc _ _ _).symm

instance : PreservesAppend (List Blob) := ⟨concat_append_list⟩
instance : PreservesEmpty (List Blob) := ⟨rfl⟩
instance : PreservesAppend (List ByteArray) where
  map_append x y := by
    change ofBytes (concatBytes (x ++ y)) = ofBytes (concatBytes x) ++ ofBytes (concatBytes y)
    rw [← concat_ofBytes, ← concat_ofBytes, ← concat_ofBytes, List.map_append, concat_append_list]

instance : PreservesEmpty (List ByteArray) := ⟨rfl⟩

instance : DynSized (List ByteArray) := DynSized.withLength (fun xs => (xs.map ByteArray.size).sum) fun xs => by
  change (concatBytes xs).size = _
  induction xs <;> simp_all [concatBytes, ByteArray.size_append]

universe u
variable {S : Type u} [Image S]
section
variable [Bytes S]

theorem toBlob_list [Sized S] (xs : List S) : toBlob xs = concat (xs.map toBlob) :=
  (listCanonImage xs).only (Silmaril.Canon.image xs).mem

instance [Sized S] : PreservesAppend (List S) where
  map_append xs ys := by rw [toBlob_list, toBlob_list, toBlob_list, List.map_append, concat_append_list]

instance [Sized S] : PreservesEmpty (List S) := ⟨rfl⟩

theorem coe_vector_append [Sized S] {n m : Nat} (x : Vector S n) (y : Vector S m) :
    ((x ++ y : Vector S (n + m)) : Blob) = (x : Blob) ++ (y : Blob) := by
  change toBlob (x ++ y).toList = toBlob x.toList ++ toBlob y.toList
  rw [Vector.toList_append, map_append]

end

namespace ByAppend

omit [Image S] in
theorem mul_eq_append [Append S] (a b : ByAppend S) : a * b = a ++ b := rfl

variable [BlobLike S] [BlobLike (ByAppend S)]

theorem toBlob_value (x : ByAppend S) : toBlob x = toBlob x.value :=
  (Silmaril.Canon.image x.value).only (Silmaril.Canon.image (V := Blob) x).mem

instance [Append S] [PreservesAppend S] : PreservesAppend (ByAppend S) where
  map_append a b := by
    rw [toBlob_value, toBlob_value, toBlob_value]
    exact map_append a.value b.value

instance [Append S] [PreservesAppend S] : PreservesMul (ByAppend S) :=
  ⟨fun a b => map_append a b⟩

instance [EmptyCollection S] [PreservesEmpty S] : PreservesEmpty (ByAppend S) :=
  ⟨(toBlob_value ∅).trans (map_empty (S := S))⟩

instance [EmptyCollection S] [PreservesEmpty S] : PreservesOne (ByAppend S) :=
  ⟨map_empty (S := ByAppend S)⟩

end ByAppend
end Blob
end Silmaril
