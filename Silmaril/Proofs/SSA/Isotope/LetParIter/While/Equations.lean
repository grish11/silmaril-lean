module

public import Silmaril.SSA.Isotope.LetParIter.While.Equations.Defs
import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

public section

namespace Silmaril.Isotope.LetParIter.While.Proofs

open Silmaril.Semantics.While.Syntax
open LetIter.ProofRelevant.Semantics

universe u v

variable {A : Type u} {G : Type v} {m : Type → Type} [Monad m] [LawfulMonad m]
  [Elgot.Iterate m] [Elgot.LawfulElgotMonad m] (a : A → m Unit) (g : G → m Test)

theorem eval_sound {c d : Cmd A G}
    (h : LetIter.LocallyNameless.Equiv false Closed .nil (lower c .nil).1 (lower d .nil).1 unit) :
    eval a g c = eval a g d := by
  have hp : (model a g).RespectsPure (ε := Bool) := fun _ h => nomatch h
  have he := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil
    (fun _ : Empty => Empty) (model a g) hp (.equiv h) (lower c .nil).2 (lower d .nil).2
    (fun i => Fin.elim0 i)
  simp only [lower_correct] at he
  exact he

/-- The proof-relevant model requires structural coercions even at exact endpoints. -/
private def coerce {X Y : Code} : Ty.Subty X Y → Value X → Value Y
  | .refl _ => id
  | .trans f g => coerce g ∘ coerce f
  | .product f g => Prod.map (coerce f) (coerce g)
  | .coprod f g => Sum.map (coerce f) (coerce g)
  | .empty _ => PEmpty.elim
  | .unit _ => fun _ => ()

private instance : TypeModel Code where
  interp := Value
  productEquiv _ _ := _root_.Equiv.refl _
  coprodEquiv _ _ := _root_.Equiv.refl _
  unitEquiv := _root_.Equiv.refl _
  emptyEquiv := ⟨PEmpty.elim, Empty.elim, (fun x => x.elim), (fun x => x.elim)⟩
  coe := coerce

theorem evalPar_sound (P : Elgot.ParallelPairing m) {c d : PCmd A G}
    (h : LetParIter.Equiv false Closed (lowerPar c .nil).2 (lowerPar d .nil).2) :
    evalPar a g P.pair c = evalPar a g P.pair d := by
  let inst : InstructionModel (Instr A G) Code Bool m :=
    { denote := (model a g).eval
      denotePure := fun _ e => nomatch e
      denote_pure := fun _ e => nomatch e }
  have he := interpret_sound (ε := Bool) P h () ()
  have hc (z : PCmd A G) : interpret (ε := Bool) P (lowerPar z .nil).2 () () =
      evalPar a g P.pair z := by
    unfold interpret
    have hC : nativeControl (τ := Code) (m := m) = iterControl Value m := by
      unfold nativeControl iterControl
      congr 1
      funext _
      ext e
      exact PEmpty.elim e
    rw [hC]
    exact lowerPar_correct a g P.pair .nil _ _ z
  exact (hc c).symm.trans (he.trans (hc d))

end Silmaril.Isotope.LetParIter.While.Proofs
