module

public import Silmaril.Prelude.Blob.Algebra.Defs
public import Silmaril.Prelude.Blob.Operations.Thms
import Init.Data.ByteArray.Lemmas

/-! # The empty byte string and concatenation -/

public section

namespace Silmaril.Blob

theorem one_eq_empty : (1 : Blob) = empty := rfl
theorem emptyCollection_eq_empty : (∅ : Blob) = empty := rfl
theorem mul_eq_append (a b : Blob) : a * b = a ++ b := rfl

@[simp] theorem out_empty : empty.out = ByteArray.empty := out_ofBytes _
@[simp] theorem out_append (a b : Blob) : (a ++ b).out = a.out ++ b.out := out_ofBytes _
@[simp] theorem length_empty : length empty = 0 := by simp [length]
@[simp] theorem empty_append (b : Blob) : empty ++ b = b := out_inj (by simp)
@[simp] theorem append_empty (b : Blob) : b ++ empty = b := out_inj (by simp)
theorem append_assoc (a b c : Blob) : (a ++ b) ++ c = a ++ (b ++ c) :=
  out_inj (by simp [ByteArray.append_assoc])

instance : PreservesAppend Blob := ⟨fun _ _ => rfl⟩
instance : PreservesMul Blob := ⟨fun _ _ => rfl⟩
instance : PreservesEmpty Blob := ⟨rfl⟩
instance : PreservesOne Blob := ⟨rfl⟩

universe u
variable {S : Type u} [Image S] [BlobLike S]

theorem coe_append [Append S] [PreservesAppend S] (x y : S) :
    ((x ++ y : S) : Blob) = (x : Blob) ++ (y : Blob) := map_append x y

theorem coe_mul [Mul S] [PreservesMul S] (x y : S) :
    ((x * y : S) : Blob) = (x : Blob) * (y : Blob) := map_mul x y

theorem coe_empty [EmptyCollection S] [PreservesEmpty S] :
    ((∅ : S) : Blob) = empty := map_empty

theorem coe_one [One S] [PreservesOne S] : ((1 : S) : Blob) = 1 := map_one

end Silmaril.Blob
