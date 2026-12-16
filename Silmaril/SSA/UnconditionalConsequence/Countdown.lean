module

public import Silmaril.SSA.UnconditionalConsequence.Model
public import Silmaril.SSA.UnconditionalConsequence.Monadic

/-! # One interpretation of the factorial signature on the natural numbers -/

@[expose] public section

namespace Silmaril.SSA.UnconditionalConsequence

open CategoryTheory _root_.SSA _root_.SSA.CalculiTranslations.Factorial
open Silmaril.SSA.CalculusInstitution Freyd.KleisliImage

universe u

namespace Countdown

abbrev Number := ULift.{u} ℕ
abbrev Input := PUnit.{u+1} × Number.{u}

def isZero : Number.{u} → PUnit.{u+1} ⊕ PUnit.{u+1}
  | ⟨0⟩ => .inl .unit
  | ⟨_ + 1⟩ => .inr .unit

def step : Number.{u} → PUnit.{u+1} ⊕ Number.{u}
  | ⟨0⟩ => .inl .unit
  | ⟨n + 1⟩ => .inr ⟨n⟩

def interpretation : Interp signature model.{u} where
  base _ := Number
  pop
    | .isZero => ↾isZero
    | .pred => ↾fun n : Number => ⟨n.down - 1⟩
    | .mul => ↾fun p : Number × Number => ⟨p.1.down * p.2.down⟩
    | .one => ↾fun _ => ⟨1⟩
  eop e := e.elim

def witness : Categorical (Type u) signature := ⟨model, interpretation⟩

theorem transition_eq : Rescan.transition interpretation.{u} = step := by
  funext ⟨n⟩
  cases n <;> rfl

/-- These are representatives before taking the cost quotient. -/
def fastBody : Cost (Input.{u} × Number.{u}) (PUnit.{u+1} ⊕ Number.{u}) :=
  Cost.pure fun p => step p.2

def fastCost : Cost Input.{u} PUnit.{u+1} :=
  Cost.reidx (fun d => (d, d.2)) (Cost.iter fastBody)

def slowBody : Cost (Input.{u} × Number.{u}) (PUnit.{u+1} ⊕ Number.{u}) :=
  Cost.bind (Cost.reidx Prod.fst fastCost) (Cost.pure fun p => step p.1.2)

def slowCost : Cost Input.{u} PUnit.{u+1} :=
  Cost.reidx (fun d => (d, d.2)) (Cost.iter slowBody)

theorem eval_fast : interpretation.{u}.interp Rescan.fast = Hom.mk fastCost := by
  rw [Rescan.fast_eval, transition_eq]
  rfl

theorem eval_slow : interpretation.{u}.interp Rescan.slow = Hom.mk slowCost := by
  rw [Rescan.slow_eval, transition_eq]
  rfl

end Countdown

end Silmaril.SSA.UnconditionalConsequence
