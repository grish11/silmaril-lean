module

public import Init.Data.Float.Float

/-! # Binary64 wire bits and raw arithmetic

NaN classification uses Float. Sign, quiet bit and payload are read from
the original word because the logical Float model canonicalizes NaNs.
Raw binary operators use Lean's Float conversions, which canonicalize NaNs
in the pinned runtime too. Only negRaw operates directly on the word.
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

/-- Admissible binary64 representation when all NaNs denote a single value. -/
abbrev Valid (u : UInt64) : Prop := isNaN u = false ∨ u = canonicalNaN

/-- Preserve every non-NaN word, including the sign of zero. -/
def normalize (u : UInt64) : UInt64 := if isNaN u then canonicalNaN else u

theorem normalize_valid (u : UInt64) : Valid (normalize u) := by
  unfold normalize
  split <;> simp_all [Valid]

/-- Propagate NaNs, then normalize the arithmetic result. Native NaNs can
carry a sign or payload different from the one in the logical model. -/
def binary (op : UInt64 → UInt64 → UInt64) (a b : UInt64) : UInt64 :=
  if isNaN a || isNaN b then canonicalNaN else normalize (op a b)

theorem binary_valid (op : UInt64 → UInt64 → UInt64) (a b : UInt64) :
    Valid (binary op a b) := by
  unfold binary
  split <;> first | exact Or.inr rfl | exact normalize_valid _

def neg (u : UInt64) : UInt64 := normalize (negRaw u)
def add := binary addRaw
def sub := binary subRaw
def mul := binary mulRaw
def div := binary divRaw

end Silmaril.IEEE754.Bits64
