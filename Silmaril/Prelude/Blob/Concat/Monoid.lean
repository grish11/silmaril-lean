module

public import Silmaril.Prelude.Blob.Concat.Thms
public import Mathlib.Algebra.Group.Defs
import Init.Data.ByteArray.Lemmas

/-! Optional Mathlib laws for collection wrappers. -/

@[expose] public section
namespace Silmaril.Blob.ByAppend

universe u
variable {α : Type u}

instance : Monoid (ByAppend ByteArray) where
  mul_assoc _ _ _ := congrArg mk ByteArray.append_assoc
  one_mul _ := congrArg mk ByteArray.empty_append
  mul_one _ := congrArg mk ByteArray.append_empty

instance : Monoid (ByAppend (List α)) where
  mul_assoc _ _ _ := congrArg mk (List.append_assoc _ _ _)
  one_mul _ := rfl
  mul_one _ := congrArg mk (List.append_nil _)

instance : Monoid (ByAppend (Array UInt8)) where
  mul_assoc _ _ _ := congrArg mk Array.append_assoc
  one_mul _ := congrArg mk Array.empty_append
  mul_one _ := congrArg mk Array.append_empty

end Silmaril.Blob.ByAppend
