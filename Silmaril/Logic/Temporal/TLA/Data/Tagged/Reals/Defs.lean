module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.Defs

/-! # Real numbers and exact decimals

The carrier is Mathlib's complete ordered field `ℝ`, which satisfies the
`IsModelOfReals` conjuncts of *Specifying Systems* Fig. 18.5a. A real that is
an integer is the tagged integer itself, so `Int ⊆ Real` holds in the value
universe as in §18.4. Every other real has its own tag with a Dedekind-cut
payload. Decimal literals are exact rationals, cast into this field.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

/-- The codes of the rationals below `r`. Distinct reals have distinct cuts. -/
noncomputable def realCode (r : ℝ) : ZFSet.{u} :=
  ZFSet.range fun q : ULift.{u} {q : ℚ // (q : ℝ) < r} => natCode (Encodable.encode q.down.val)

namespace Value

/-- Integral reals normalize to the integer embedding. -/
noncomputable def real (r : ℝ) : Value.{u} :=
  open Classical in
  if (⌊r⌋ : ℝ) = r then integer ⌊r⌋ else tagged .real (realCode r)

noncomputable def asReal : Value.{u} → Option ℝ := decode real

/-- Ordinary real division. The reference chooses a real `c` with `a = b * c`,
which is unique exactly when `b ≠ 0`. A zero divisor and non-real operands use
the caller's fixed policy. -/
noncomputable def div (policy : Unspecified.{u}) (x y : Value.{u}) : Value.{u} :=
  match x.asReal, y.asReal with
  | some a, some b => if b ≠ 0 then real (a / b) else policy .div [x, y]
  | _, _ => policy .div [x, y]

end Value

noncomputable def SetData.reals : SetData.{u} :=
  ⟨ZFSet.range (fun r : ULift.{u} ℝ => (Value.real.{u} r.down).code)⟩

namespace Decimal

/-- The natural number written by a list of decimal digits, most significant first. -/
def digitsValue (digits : List Char) : Nat :=
  digits.foldl (fun acc c => 10 * acc + (c.toNat - '0'.toNat)) 0

/-- §16.1.11: `c₁⋯cₘ.d₁⋯dₙ` is `c₁⋯cₘd₁⋯dₙ / 10ⁿ`. -/
def numerator (whole : Nat) (digits : List Char) : Nat :=
  whole * 10 ^ digits.length + digitsValue digits

def denominator (digits : List Char) : Nat := 10 ^ digits.length

/-- The exact rational denoted by a decimal literal with the given digits. -/
def value (whole : Nat) (digits : List Char) : ℚ :=
  (numerator whole digits : ℚ) / denominator digits

/-- The parser's fractional text must be a nonempty run of ASCII digits. -/
def valid (digits : List Char) : Bool :=
  !digits.isEmpty && digits.all Char.isDigit

end Decimal

/-- The real denoted by a decimal literal. -/
noncomputable def Value.decimal (whole : Nat) (digits : List Char) : Value.{u} :=
  real (Decimal.value whole digits)

end Silmaril.Logic.Temporal.TLA.Data.Tagged
