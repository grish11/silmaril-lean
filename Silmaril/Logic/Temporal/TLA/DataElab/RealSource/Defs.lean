module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Thms
public import Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-! An opt-in exact-decimal interpretation of the pinned Reals signature.

It extends the integer profile with `Real` and `/` from the pinned `Reals`
module. `Infinity` is declared with its source identity but has no
interpretation, so a call to it is a missing-primitive diagnostic. Decimal
literals lower to the attested `/` applied to two natural numerals, following
*Specifying Systems* §16.1.11.
-/

namespace Silmaril.Logic.Temporal.TLA.DataElab.RealSource

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy numericSignature)

universe u

@[expose] public section

def realsId : ModuleId := "tlaplus/" ++ IntegerSource.revision ++ "/real-signatures/Reals"

inductive RealPrimitive where
  | reals | div
  deriving DecidableEq, Repr

def RealPrimitive.arity : RealPrimitive → Nat
  | .reals => 0
  | .div => 2

/-- Reals members in original source unit order, with arity and admitted interpretation. -/
def members : List (Name × Nat × Option RealPrimitive) :=
  [(.ident "Real", 0, some .reals), (.symbol .infix "/", 2, some .div),
    (.ident "Infinity", 0, none)]

/-- Link `realsId` only to the signature attested against the pinned source. -/
def inputs : Registry :=
  IntegerSource.inputs ++
    [(realsId, .signature "Reals" [("Integers", IntegerSource.integersId)]
      (members.map fun (op, arity, _) => .operator op (List.replicate arity .expression)))]

abbrev Operator := NumericPrimitive ⊕ RealPrimitive

def Operator.arity : Operator → Nat
  | .inl op => op.arity
  | .inr op => op.arity

def operatorAt : BindingId → Option Operator
  | id@(.declared ⟨moduleId, [.member index]⟩) =>
    if moduleId = realsId then do
      let (_, _, op) ← members[index]?
      return .inr (← op)
    else (IntegerSource.operatorAt id).map .inl
  | _ => none

def signature : ExternalSignature := fun id => (operatorAt id).map Operator.arity

def divId : BindingId := .declared ⟨realsId, [.member 1]⟩

theorem signature_div : signature divId = some 2 := by decide

/-- Numerator and denominator numerals of a well-formed decimal literal. -/
def decimalTerm? (whole : Nat) (digits : List Char) : Option (Term signature) :=
  if Data.Tagged.Decimal.valid digits then
    some (.external divId 2 signature_div
      [.numeral (Data.Tagged.Decimal.numerator whole digits),
        .numeral (Data.Tagged.Decimal.denominator digits)])
  else none

/-- All operands contribute to the result level. -/
def levels (registry : CheckedRegistry) : Levels.ExternalLevels :=
  IntegerSource.levels registry ++
    members.zipIdx.filterMap fun ((_, arity, _), index) =>
      let binding := BindingId.declared ⟨realsId, [.member index]⟩
      if (registry.findBinding binding).isSome then
        some (binding, ⟨.constant, List.replicate arity ⟨.action, true⟩⟩)
      else none

end

private def lowerDecimal (site : Site) (whole : Nat) (digits : String) :
    LowerM (Term signature) :=
  match decimalTerm? whole digits.toList with
  | some term => pure term
  | none => fail site (.unsupported .literal)

/-- Check levels and lower a nullary definition in the same signature registry. -/
public def lowerState (registry : CheckedRegistry) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic (CheckedExpr signature) :=
  Endpoints.lowerStateIn registry (levels registry) signature .core maxDepth id
    { decimal := lowerDecimal }

@[expose] public noncomputable def realDivision (policy : Unspecified.{u}) : Primitive Value.{u} 2 where
  apply
    | [a, b] => Value.div policy a b
    | _ => Value.set SetData.empty
  spec args result := ∀ a b : ℝ, args = [Value.real a, Value.real b] → b ≠ 0 →
    result = Value.real (a / b)
  sound := by
    rintro _ _ a b rfl hb
    exact Value.div_real policy a b hb

@[expose] public def constantPrimitive (value : Value.{u}) : Primitive Value.{u} 0 where
  apply := fun _ => value
  spec := fun _ result => result = value
  sound := fun _ _ => rfl

@[expose] public noncomputable def RealPrimitive.interpret (policy : Policy.{u}) :
    (op : RealPrimitive) → Primitive Value.{u} op.arity
  | .reals => constantPrimitive (Value.set SetData.reals)
  | .div => realDivision policy.numeric

@[expose] public noncomputable def interpretOperator (policy : Policy.{u}) (arity : Nat) :
    (op : Option Operator) → op.map Operator.arity = some arity → Primitive Value.{u} arity
  | none, admitted => by simp at admitted
  | some (.inl op), admitted => (Option.some.inj admitted) ▸ policy.primitive op
  | some (.inr op), admitted => (Option.some.inj admitted) ▸ op.interpret policy

@[expose] public noncomputable def external (policy : Policy.{u}) : ExternalInterpretation Value.{u} signature :=
  fun id arity => interpretOperator policy arity (operatorAt id)

end Silmaril.Logic.Temporal.TLA.DataElab.RealSource
