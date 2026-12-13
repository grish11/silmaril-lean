module

public import Silmaril.Prelude.IEEE754.Bits64.Defs
import Silmaril.Prelude.IEEE754.Bits64.Thms

/-! # Binary64 storage shared by the prelude and relational SQLite models -/

@[expose] public section

namespace Silmaril.SQLite.Relational

open Silmaril.IEEE754

/-- IEEE binary64 bits, excluding NaNs. Equality distinguishes signed zeros and admits both
infinities. This is representation equality, separate from SQL equality. -/
structure Real where
  bits : UInt64
  notNaN : (Float.Model.ofBits bits).isNaN = false
  deriving DecidableEq, Repr

/-- Reject every NaN bit pattern and retain the original bits otherwise. -/
def Real.ofBits (bits : UInt64) : Option Real :=
  if h : Bits64.isNaN bits = false then some ⟨bits, h⟩ else none

namespace Real

/-- The executable binary64 value. -/
def toFloat (a : Real) : Float := Float.ofBits a.bits

/-- Checked conversion, also used for arithmetic results. -/
def ofFloat? (a : Float) : Option Real := ofBits a.toBits

/-- IEEE 754 arithmetic, returning `none` on NaN. This layer models binary64
operations, independently of SQL operator evaluation and coercions. -/
def add? (a b : Real) : Option Real := ofBits (Bits64.addRaw a.bits b.bits)
def sub? (a b : Real) : Option Real := ofBits (Bits64.subRaw a.bits b.bits)
def mul? (a b : Real) : Option Real := ofBits (Bits64.mulRaw a.bits b.bits)
def div? (a b : Real) : Option Real := ofBits (Bits64.divRaw a.bits b.bits)

def zero : Real := ⟨0, by decide +kernel⟩
def negZero : Real := ⟨0x8000000000000000, by decide +kernel⟩
def infinity : Real := ⟨0x7ff0000000000000, by decide +kernel⟩
def negInfinity : Real := ⟨0xfff0000000000000, by decide +kernel⟩

theorem signFlip_isNaN (bits : UInt64) :
    (Float.Model.ofBits (bits ^^^ negZero.bits)).isNaN =
    (Float.Model.ofBits bits).isNaN :=
  Bits64.isNaN_negRaw bits

/-- Negation changes exactly the sign bit. -/
def neg (a : Real) : Real :=
  ⟨Bits64.negRaw a.bits, (signFlip_isNaN a.bits).trans a.notNaN⟩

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

/-- Non-NaNs and a single canonical NaN, represented by a word and an erased
proof. Equality compares bits. This type has no SQL NULL constructor. -/
structure Real? where
  bits : UInt64
  valid : Bits64.Valid bits
  deriving Repr, DecidableEq

namespace Real?

def nan : Real? := ⟨Bits64.canonicalNaN, .inr rfl⟩
def real (r : Real) : Real? := ⟨r.bits, .inl r.notNaN⟩

/-- Always succeeds, canonicalizing any NaN. -/
def ofBits (bits : UInt64) : Real? := ⟨Bits64.normalize bits, Bits64.normalize_valid bits⟩

/-- Accept only admissible words, preserving the input exactly. -/
def ofBits? (bits : UInt64) : Option Real? :=
  if h : Bits64.Valid bits then some ⟨bits, h⟩ else none

def toFloat (x : Real?) : Float := Float.ofBits x.bits
def ofFloat (x : Float) : Real? := ofBits x.toBits

/-- Here `none` represents NaN. SQL NULL belongs to the separate SQL types. -/
def toOption (x : Real?) : Option Real := Real.ofBits x.bits

def ofOption : Option Real → Real?
  | none => nan
  | some r => real r

def lift (op : Real → Real → Option Real) (a b : Real?) : Real? :=
  ofOption (SQLite.Relational.Real.lift op a.toOption b.toOption)

def binary (op : UInt64 → UInt64 → UInt64) (a b : Real?) : Real? :=
  ⟨Bits64.binary op a.bits b.bits, Bits64.binary_valid op a.bits b.bits⟩

instance : Neg Real? := ⟨fun a => ofBits (Bits64.negRaw a.bits)⟩
instance : Add Real? := ⟨binary Bits64.addRaw⟩
instance : Sub Real? := ⟨binary Bits64.subRaw⟩
instance : Mul Real? := ⟨binary Bits64.mulRaw⟩
instance : Div Real? := ⟨binary Bits64.divRaw⟩

end Real?

/-- Compatibility spelling of `Real?`. -/
abbrev Binary64 := Real?

namespace Binary64
export Real? (nan real ofOption ofBits lift)
abbrev bits (x : Binary64) : UInt64 := Real?.bits x
abbrev toOption (x : Binary64) : Option Real := Real?.toOption x
end Binary64

end Silmaril.IEEE754
