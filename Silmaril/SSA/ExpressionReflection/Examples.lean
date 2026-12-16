module

public import Silmaril.SSA.ExpressionReflection.Thms

/-! Consistency, calls with no replies, and the scope of conservativity. -/

@[expose] public section

namespace SSA.ExpressionReflection.Examples

open LexEquations

/-- One atom, a pure instruction from the atom to zero, and an
effectful instruction from unit to the atom. -/
def sig : Sig :=
  ⟨Unit, Unit, Unit, fun _ => .base (), fun _ => .zero, fun _ => .unit, fun _ => .base ()⟩

theorem empty_context : Possible ([] : Ctx sig) :=
  (possible_iff_model _).2 ⟨⟨fun _ => Empty, fun _ x => Empty.elim x⟩, ⟨()⟩⟩

theorem impossible_input : ¬ Possible ([.base ()] : Ctx sig) :=
  fun h => h ⟨.pop () (.var .z)⟩

example : ¬ Eqv (.inl .unit : Tm sig .imp [] (.sum .unit .unit)) (.inr .unit) :=
  (possible_iff_separate _).mp empty_context

/-- The two instructions unconditionally have empty result types. -/
def noReplies : Sig :=
  ⟨Empty, Empty, Bool, Empty.elim, Empty.elim, fun _ => .unit, fun _ => .zero⟩

def invoke (f : Bool) : Tm noReplies .imp [.unit] .unit :=
  .let_ (.eop f (.var .z)) .unit

theorem can_invoke : Possible ([.unit] : Ctx noReplies) :=
  (possible_iff_model _).2 ⟨⟨Empty.elim, fun p => nomatch p⟩, ⟨((), ())⟩⟩

theorem calls_distinct : ¬ Eqv (invoke false) (invoke true) :=
  fun e => Bool.noConfusion (first_call can_invoke e)

/-- A derivation comparing pure calls can be confined to the value rules. -/
example {S : Sig} {Γ : Ctx S} (p : S.POp) (a b : Tm S .pure Γ (S.psrc p))
    (e : Eqv a.up b.up) : ValueEq (.pop p a) (.pop p b) := by
  apply value_iff.mpr
  simpa only [Tm.up] using Eqv.pop_congr p e

/-- Even iteration with an immediately terminating body is excluded
from standalone paper derivations. -/
def once (S : Sig) : Tm S .imp [] .unit := .iter .unit (.inl .unit)

theorem outside_paper (S : Sig) :
    Eqv (once S) (once S) ∧ ¬ ExprEq .paper (once S) (once S) :=
  ⟨.refl _, fun h => Fragment.noConfusion h.endpoints.1⟩

end SSA.ExpressionReflection.Examples
