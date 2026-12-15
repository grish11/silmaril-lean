module

public import Silmaril.Prelude.Blob.Length.Thms
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Logic.Equiv.Defs

/-! # Optional Mathlib interfaces for length refinements -/

@[expose] public section
namespace Silmaril.KnownBlob

/-- Both directions use the stored length or index. -/
def sigmaEquiv : KnownBlob ≃ Sigma FinBlob where
  toFun := toSigma
  invFun := ofSigma
  left_inv := ofSigma_toSigma
  right_inv := toSigma_ofSigma

instance : Monoid KnownBlob where
  mul_assoc := append_assoc
  one_mul := empty_append
  mul_one := append_empty

end Silmaril.KnownBlob
