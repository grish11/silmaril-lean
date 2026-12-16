module

public import Silmaril.SSA.FiniteConsequence.Principal.Observation
import Silmaril.Proofs.SSA.FiniteConsequence.Principal.Operations

/-!
# Lifting convergence through Krishnaswami's syntax

The context comparison follows Neel Krishnaswami's heterogeneous
congruence proof in `lean/SSA/Model/Transport.lean`.
-/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence.Principal

open Filter CategoryTheory MonoidalCategory _root_.SSA
open Silmaril.SSA.FiniteConsequence Principal

universe u
variable {S : Sig} (I : Interp S ideals.{u}) {Γ : Ctx S} {A : S.Ty} {ε : Eff}

private theorem instruction (e : S.EOp) :
    Approximates atTop (I.eop e) (fun s : Bounds I => (approx I s).eop e) := by
  classical
  refine ⟨fun s => (guard (op I e).ret (s e).val).val, ⟨fun _ => rfl, ?_⟩, fun _ => .rfl⟩
  intro X
  change ∀ᶠ s : Bounds I in atTop, X ⊆ (s e).val ↔ (op I e).small X
  by_cases h : (op I e).small X
  · let b : Bounds I := Function.update (empty I) e ⟨X, h⟩
    have eq : (b e).val = X := congrArg Subtype.val (Function.update_self e ⟨X, h⟩ (empty I))
    exact (eventually_ge_atTop b).mono fun s hs => iff_of_true (eq ▸ hs e) h
  · exact .of_forall fun s => iff_of_false (fun t => h ((op I e).subset t (s e).property)) h

private theorem ctx (s : Bounds I) : ∀ Γ, I.ctx Γ = (approx I s).ctx Γ
  | [] => rfl
  | A :: Γ => congrArg (fun X => X ⊗ I.ty A) (ctx s Γ)

private theorem var (s : Bounds I) (x : Var Γ A) : HEq (I.var x) ((approx I s).var x) := by
  induction x with
  | z => exact HEqC.snd (ctx I s _) rfl
  | s _ ih =>
    exact HEqC.comp (HEqC.tensor_eq (ctx I s _) rfl) (ctx I s _) rfl
      (HEqC.fst (ctx I s _) rfl) ih

local macro "obs_congr" : tactic => `(tactic|
  repeat' first
  | assumption
  | exact instruction _ _
  | apply obs_bind
  | apply obs_reidx
  | apply obs_pure
  | apply obs_case
  | apply obs_iter
  | apply obs_abort
  | intro s
  | exact ctx _ _ _
  | exact var _ _ _
  | rfl
  | apply HEqC.tensor_eq
  | apply HEqC.comp
  | apply HEqC.lift
  | apply HEqC.toUnit
  | apply HEqC.fst
  | apply HEqC.snd)

theorem evaluate (t : Tm S ε Γ A) :
    Approximates atTop (I.interp t) (fun s : Bounds I => (approx I s).interp t) := by
  induction t <;> simp only [Interp.interp] <;> obs_congr

end Silmaril.Proofs.SSA.FiniteConsequence.Principal
