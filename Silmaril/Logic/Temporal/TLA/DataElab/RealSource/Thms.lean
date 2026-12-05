module

public import Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.RealSource.Defs

/-! Laws of the exact-decimal source profile. -/

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.RealSource

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)

universe u

variable (policy : Policy.{u})

theorem external_integer_apply {id : BindingId} {op : NumericPrimitive} {arity : Nat}
    (found : operatorAt id = some (.inl op)) (admitted : signature id = some arity)
    (args : List Value.{u}) :
    (external policy id arity admitted).apply args = (policy.primitive op).apply args := by
  revert admitted
  unfold external signature
  rw [found]
  exact fun admitted => by cases Option.some.inj admitted; rfl

theorem external_real_apply {id : BindingId} {op : RealPrimitive} {arity : Nat}
    (found : operatorAt id = some (.inr op)) (admitted : signature id = some arity)
    (args : List Value.{u}) :
    (external policy id arity admitted).apply args = (op.interpret policy).apply args := by
  revert admitted
  unfold external signature
  rw [found]
  exact fun admitted => by cases Option.some.inj admitted; rfl

@[simp] theorem div_apply (x y : Value.{u}) :
    (RealPrimitive.interpret policy .div).apply [x, y] = Value.div policy.numeric x y := rfl

@[simp] theorem reals_apply :
    (RealPrimitive.interpret policy .reals).apply [] = Value.set SetData.reals := rfl

theorem operatorAt_div : operatorAt divId = some (.inr .div) := by decide

theorem decimalTerm?_isSome {whole : Nat} {digits : List Char} :
    (decimalTerm? whole digits).isSome ↔ Data.Tagged.Decimal.valid digits := by
  unfold decimalTerm?
  split <;> simp_all

/-- Exact decimal denotation: an admitted literal evaluates to the real
`c₁⋯cₘd₁⋯dₙ / 10ⁿ` under every tagged policy and valuation. -/
theorem eval_decimalTerm {whole : Nat} {digits : List Char} {term : Term signature}
    (h : decimalTerm? whole digits = some term) (valuation : Valuation Value.{u})
    (witnesses : Nat → Value.{u}) :
    term.eval policy.operations policy.booleans (external policy) valuation witnesses =
      Value.decimal whole digits := by
  unfold decimalTerm? at h
  split at h
  · cases h
    simp only [Term.eval, Term.evalList, Policy.numeral_eq]
    rw [external_real_apply policy operatorAt_div, div_apply,
      Value.decimal_eq_div policy.numeric]
    rfl
  · cases h

end Silmaril.Logic.Temporal.TLA.DataElab.RealSource
