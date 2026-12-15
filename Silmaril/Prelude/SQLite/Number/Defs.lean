module

public import Silmaril.Prelude.SQLite.Defs

/-! # Arithmetic on SQLite numeric storage values -/

@[expose] public section

namespace Silmaril.SQLite

inductive Number where
  | integer (value : Int64)
  | real (value : Real)
  deriving DecidableEq, Repr

abbrev Number? := Option Number

namespace Number

/-- Round the unsigned magnitude once, including at INT64_MIN. -/
def toFloat : Number → Float
  | .real r => r.toFloat
  | .integer i =>
    let f := i.toInt.natAbs.toUInt64.toFloat
    if i < 0 then -f else f

/-- Truncate towards zero and saturate to the signed 64-bit range. -/
def toInt64 : Number → Int64
  | .integer i => i
  | .real r =>
    let f := r.toFloat
    if f >= (0x8000000000000000 : UInt64).toFloat then Int64.maxValue
    else if f <= -(0x8000000000000000 : UInt64).toFloat then Int64.minValue
    else if f < 0 then -(-f).toUInt64.toInt64
    else f.toUInt64.toInt64

def ofFloat? (f : Float) : Number? := (Real.ofFloat? f).map real

/-- On overflow, recompute with separately rounded operands. -/
def binary (intOp : Int → Int → Int) (floatOp : Float → Float → Float)
    (a b : Number) : Number? := Id.run do
  if let (.integer x, .integer y) := (a, b) then
    let n := intOp x.toInt y.toInt
    if n.toInt64.toInt = n then return some (.integer n.toInt64)
  return ofFloat? (floatOp a.toFloat b.toFloat)

def add? := binary (· + ·) (· + ·)
def sub? := binary (· - ·) (· - ·)
def mul? := binary (· * ·) (· * ·)

def div? (a b : Number) : Number? :=
  if b.toFloat == 0 then none else binary Int.tdiv (· / ·) a b

/-- A REAL operand forces a REAL result even after integer remainder. -/
def mod? (a b : Number) : Number? :=
  let y := b.toInt64
  if y = 0 then none
  else
    let r := integer (Int.tmod a.toInt64.toInt y.toInt).toInt64
    match a, b with
    | .integer _, .integer _ => some r
    | _, _ => ofFloat? r.toFloat

/-- SQLite evaluates unary minus on a bound value as subtraction from zero. -/
def neg : Number → Number
  | .integer i =>
    if i = Int64.minValue then .real ⟨0x43e0000000000000, by decide +kernel⟩
    else .integer (-i)
  | .real r => .real (if r = Real.zero then Real.zero else -r)

instance : Neg Number := ⟨neg⟩
instance : HAdd Number Number Number? := ⟨add?⟩
instance : HSub Number Number Number? := ⟨sub?⟩
instance : HMul Number Number Number? := ⟨mul?⟩
instance : HDiv Number Number Number? := ⟨div?⟩
instance : HMod Number Number Number? := ⟨mod?⟩

def lift (op : Number → Number → Number?) (a b : Number?) : Number? :=
  do op (← a) (← b)

instance : Neg Number? := ⟨Option.map neg⟩
instance : Add Number? := ⟨lift add?⟩
instance : Sub Number? := ⟨lift sub?⟩
instance : Mul Number? := ⟨lift mul?⟩
instance : Div Number? := ⟨lift div?⟩
instance : Mod Number? := ⟨lift mod?⟩

end Number
end Silmaril.SQLite
