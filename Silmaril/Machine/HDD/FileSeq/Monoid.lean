module

public import Silmaril.Machine.HDD.FileSeq.Thms
public import Mathlib.Algebra.Group.Defs

/-! Optional Mathlib laws for descriptor lists. -/

@[expose] public section
namespace Silmaril.Machine.HDD.FileSeq

instance : Monoid FileSeq where
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one

end Silmaril.Machine.HDD.FileSeq
