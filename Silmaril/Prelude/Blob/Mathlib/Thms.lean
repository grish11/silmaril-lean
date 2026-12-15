module

public import Silmaril.Prelude.Blob.Language.Thms
public import Silmaril.Prelude.Blob.Order.Thms
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Order.Defs.LinearOrder

/-! # Standard algebra and order instances

Only this opt-in header needs Mathlib. The instances use the same operations
and relations as the lightweight headers.
-/

@[expose] public section

namespace Silmaril

noncomputable instance : Monoid Blob where
  mul := (· * ·)
  one := 1
  mul_assoc := Blob.append_assoc
  one_mul := Blob.empty_append
  mul_one := Blob.append_empty

instance : Monoid BlobSet where
  mul := (· * ·)
  one := 1
  mul_assoc := BlobSet.mul_assoc
  one_mul := BlobSet.one_mul
  mul_one := BlobSet.mul_one

/-- Embedding a word as the language containing just that word. -/
noncomputable def Blob.singletonHom : Blob →* BlobSet where
  toFun := Blob.toBlobSet
  map_one' := Blob.toBlobSet_one
  map_mul' := Blob.toBlobSet_mul

/-- Pack a multiplicative, unit-preserving interpretation as a homomorphism. -/
noncomputable def Blob.toBlobHom (S : Type _) [Blob.Image S] [BlobLike S] [Monoid S]
    [Blob.PreservesMul S] [Blob.PreservesOne S] : S →* Blob where
  toFun := Blob.toBlob
  map_one' := Blob.map_one
  map_mul' := Blob.map_mul

instance : PartialOrder BlobSet where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := BlobSet.le_refl
  le_trans _ _ _ := BlobSet.le_trans
  le_antisymm _ _ := BlobSet.le_antisymm

noncomputable instance : LinearOrder Blob where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := Blob.le_refl
  le_trans _ _ _ := Blob.le_trans
  le_antisymm _ _ := Blob.le_antisymm
  lt_iff_le_not_ge := Blob.lt_iff_le_not_ge
  le_total := Blob.le_total
  toDecidableLE a b := inferInstanceAs (Decidable (a.out ≤ b.out))
  compare := compare
  compare_eq_compareOfLessAndEq a b := by
    simp only [compareOfLessAndEq, ← Blob.compare_eq_lt, ← Blob.compare_eq_eq]
    cases compare a b <;> rfl

end Silmaril
