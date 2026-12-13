module

import Silmaril.Prelude.IEEE754.Thms
meta import Silmaril.Prelude.IEEE754.Defs

namespace Silmaril.IEEE754

example : Real?.ofBits 0xfff0000000000001 = .nan := by decide +kernel
example : (Real?.ofBits 0x7ff8000000000012).bits = 0x7ff8000000000000 := by decide +kernel
example : Real?.ofBits? 0xfff8000000000000 = none ∧
    Real?.ofBits? 0x7ff0000000000001 = none ∧
    Real?.ofBits? 0x7ff8000000000000 = some .nan := by decide +kernel
example : Real?.real Real.infinity * Real?.real Real.zero = .nan := by decide +kernel
example : -Real?.nan = .nan ∧ -Real?.real Real.zero = Real?.real Real.negZero := by decide +kernel
example (x : Real?) : Real?.nan + x = .nan := by
  apply (Real?.toOption_eq_none _).mp
  rw [Real?.toOption_add, Real?.toOption_nan]
  rfl
example (a b : Real) : (Real?.real a / Real?.real b).toOption = a / b := by
  rw [Real?.toOption_div, Real?.toOption_real, Real?.toOption_real]

example (x : Real?) : (Real?.ofOption x.toOption).bits = x.bits := by simp
example (x : Binary64) : Binary64.ofBits x.bits = x := Binary64.ofBits_bits x

-- The model chooses a positive quiet NaN. Native execution need only
-- agree on its classification and the normalized result.
example : Bits64.divRaw 0 0 = Bits64.canonicalNaN := by decide +kernel
#guard Bits64.isNaN (Bits64.divRaw 0 0)
#guard Bits64.div 0 0 == Bits64.canonicalNaN
#guard (Real?.ofBits 0xfff8000000000012).bits == Bits64.canonicalNaN
#guard (Real?.ofBits? 0xfff0000000000001).isNone

end Silmaril.IEEE754
