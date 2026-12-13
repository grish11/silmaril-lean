module

public import Init.Data.Float.Float
import Silmaril.Proofs.Prelude.IEEE754.Sign

/-! # Binary64 storage shared by the prelude and relational SQLite models -/

@[expose] public section

namespace Silmaril.SQLite.Relational

/-- IEEE binary64 bits, excluding NaNs. Equality distinguishes signed zeros and admits both
infinities. This is representation equality, separate from SQL equality. -/
structure Real where
  bits : UInt64
  notNaN : (Float.Model.ofBits bits).isNaN = false
  deriving DecidableEq, Repr

/-- Reject every NaN bit pattern and retain the original bits otherwise. -/
def Real.ofBits (bits : UInt64) : Option Real :=
  if h : (Float.Model.ofBits bits).isNaN = false then some ⟨bits, h⟩ else none

namespace Real

/-- The executable binary64 value. -/
def toFloat (a : Real) : Float := Float.ofBits a.bits

/-- Checked conversion, also used for arithmetic results. -/
def ofFloat? (a : Float) : Option Real := ofBits a.toBits

/-- IEEE 754 arithmetic, returning `none` on NaN. This layer models binary64
operations, independently of SQL operator evaluation and coercions. -/
def add? (a b : Real) : Option Real := ofFloat? (toFloat a + toFloat b)
def sub? (a b : Real) : Option Real := ofFloat? (toFloat a - toFloat b)
def mul? (a b : Real) : Option Real := ofFloat? (toFloat a * toFloat b)
def div? (a b : Real) : Option Real := ofFloat? (toFloat a / toFloat b)

def zero : Real := ⟨0, by decide +kernel⟩
def negZero : Real := ⟨0x8000000000000000, by decide +kernel⟩
def infinity : Real := ⟨0x7ff0000000000000, by decide +kernel⟩
def negInfinity : Real := ⟨0xfff0000000000000, by decide +kernel⟩

theorem signFlip_isNaN (bits : UInt64) :
    (Float.Model.ofBits (bits ^^^ negZero.bits)).isNaN =
    (Float.Model.ofBits bits).isNaN :=
  Silmaril.Proofs.Prelude.IEEE754.signFlip bits

/-- Negation changes exactly the sign bit. -/
def neg (a : Real) : Real :=
  ⟨a.bits ^^^ negZero.bits, (signFlip_isNaN a.bits).trans a.notNaN⟩

instance : Neg Real := ⟨neg⟩
instance : HAdd Real Real (Option Real) := ⟨add?⟩
instance : HSub Real Real (Option Real) := ⟨sub?⟩
instance : HMul Real Real (Option Real) := ⟨mul?⟩
instance : HDiv Real Real (Option Real) := ⟨div?⟩

/-- Lift partial arithmetic by propagating absent operands. -/
def lift (op : Real → Real → Option Real) (a b : Option Real) : Option Real :=
  do op (← a) (← b)

instance : Neg (Option Real) := ⟨Option.map neg⟩
instance : Add (Option Real) := ⟨lift add?⟩
instance : Sub (Option Real) := ⟨lift sub?⟩
instance : Mul (Option Real) := ⟨lift mul?⟩
instance : Div (Option Real) := ⟨lift div?⟩

end Real
end Silmaril.SQLite.Relational

namespace Silmaril.IEEE754

export SQLite.Relational (Real)

namespace Real
export SQLite.Relational.Real (bits notNaN ofBits toFloat ofFloat? add? sub? mul? div?
  neg zero negZero infinity negInfinity signFlip_isNaN)
end Real

/-- Binary64 with a single NaN. Equality compares representations. -/
inductive Binary64 where
  | nan
  | real (value : Real)
  deriving Repr, DecidableEq

namespace Binary64

def toOption : Binary64 → Option Real
  | .nan => none
  | .real x => some x

def ofOption : Option Real → Binary64
  | none => .nan
  | some x => .real x

def ofBits (bits : UInt64) : Binary64 := ofOption (Real.ofBits bits)

def bits : Binary64 → UInt64
  | .nan => 0x7ff8000000000000
  | .real x => x.bits

def lift (op : Real → Real → Option Real) (a b : Binary64) : Binary64 :=
  ofOption (SQLite.Relational.Real.lift op a.toOption b.toOption)

instance : Neg Binary64 := ⟨fun x => ofOption (x.toOption.map Real.neg)⟩
instance : Add Binary64 := ⟨lift Real.add?⟩
instance : Sub Binary64 := ⟨lift Real.sub?⟩
instance : Mul Binary64 := ⟨lift Real.mul?⟩
instance : Div Binary64 := ⟨lift Real.div?⟩

end Binary64
end Silmaril.IEEE754
