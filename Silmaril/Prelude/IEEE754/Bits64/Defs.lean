module

public import Init.Data.Float.Float

/-! # Binary64 wire bits and raw arithmetic

NaN classification uses Float. Sign, quiet bit and payload are read from
the original word because the logical Float model canonicalizes NaNs.
Native arithmetic can return different NaN bits from the logical model.
-/

@[expose] public section

namespace Silmaril.IEEE754.Bits64

def canonicalNaN : UInt64 := 0x7ff8000000000000

def signBit (u : UInt64) : Bool := u >>> 63 != 0
def exponent (u : UInt64) : UInt64 := (u >>> 52) &&& 0x7ff
def fraction (u : UInt64) : UInt64 := u &&& 0x000fffffffffffff
def quietBit (u : UInt64) : Bool := u &&& 0x0008000000000000 != 0

/-- Low 51 bits, excluding the quiet bit. Interpret only for NaNs. -/
def payload (u : UInt64) : UInt64 := u &&& 0x0007ffffffffffff

def isNaN (u : UInt64) : Bool := (Float.ofBits u).isNaN
def isInf (u : UInt64) : Bool := (Float.ofBits u).isInf
def isFinite (u : UInt64) : Bool := (Float.ofBits u).isFinite

def isCanonicalNaN (u : UInt64) : Bool := u == canonicalNaN
def isNoncanonicalNaN (u : UInt64) : Bool := isNaN u && u != canonicalNaN
def isQuietNaN (u : UInt64) : Bool := isNaN u && quietBit u
def isSignalingNaN (u : UInt64) : Bool := isNaN u && !quietBit u

def isNormal (u : UInt64) : Bool := exponent u != 0 && exponent u != 0x7ff
def isSubnormal (u : UInt64) : Bool := exponent u == 0 && fraction u != 0
def isPosZero (u : UInt64) : Bool := u == 0
def isNegZero (u : UInt64) : Bool := u == 0x8000000000000000
def isZero (u : UInt64) : Bool := isPosZero u || isNegZero u

def negRaw (u : UInt64) : UInt64 := u ^^^ 0x8000000000000000

def addRaw (a b : UInt64) : UInt64 := (Float.ofBits a + Float.ofBits b).toBits
def subRaw (a b : UInt64) : UInt64 := (Float.ofBits a - Float.ofBits b).toBits
def mulRaw (a b : UInt64) : UInt64 := (Float.ofBits a * Float.ofBits b).toBits
def divRaw (a b : UInt64) : UInt64 := (Float.ofBits a / Float.ofBits b).toBits

end Silmaril.IEEE754.Bits64
