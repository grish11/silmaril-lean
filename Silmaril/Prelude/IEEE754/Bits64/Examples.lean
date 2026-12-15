module

public import Silmaril.Prelude.IEEE754.Bits64.Thms

/-! # Binary64 boundary checks -/

namespace Silmaril.IEEE754.Bits64

example : isQuietNaN canonicalNaN ∧ isCanonicalNaN canonicalNaN := by decide +kernel

example : isQuietNaN 0xfff8000000000012 ∧ isNoncanonicalNaN 0xfff8000000000012 ∧
    signBit 0xfff8000000000012 ∧ payload 0xfff8000000000012 = 18 := by decide +kernel

example : isSignalingNaN 0x7ff0000000000001 ∧ isSignalingNaN 0xfff0000000000001 ∧
    isNoncanonicalNaN 0x7ff0000000000001 := by decide +kernel

example : isInf 0x7ff0000000000000 ∧ isInf 0xfff0000000000000 := by decide +kernel

example : isPosZero 0 ∧ isNegZero (negRaw 0) ∧ isFinite (negRaw 0) := by decide +kernel

example : isSubnormal 1 ∧ isSubnormal 0x000fffffffffffff ∧
    isNormal 0x0010000000000000 ∧ isFinite 0x7fefffffffffffff := by decide +kernel

example : addRaw 0x000fffffffffffff 1 = 0x0010000000000000 ∧
    subRaw 0x0010000000000000 1 = 0x000fffffffffffff := by decide +kernel

example : isInf (mulRaw 0x7fefffffffffffff 0x4000000000000000) ∧
    isNaN (divRaw 0 0) := by decide +kernel

end Silmaril.IEEE754.Bits64
