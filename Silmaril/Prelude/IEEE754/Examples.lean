module

import Silmaril.Prelude.IEEE754.Thms

namespace Silmaril.IEEE754

example : Binary64.ofBits 0xfff0000000000001 = .nan := by decide +kernel
example : (Binary64.ofBits 0x7ff8000000000012).bits = 0x7ff8000000000000 := by decide +kernel
example : Binary64.real Real.infinity * Binary64.real Real.zero = .nan := by decide +kernel
example (x : Binary64) : Binary64.nan + x = .nan := rfl
example (a b : Real) : (Binary64.real a / Binary64.real b).toOption = a / b :=
  Binary64.toOption_lift _ _ _

end Silmaril.IEEE754
