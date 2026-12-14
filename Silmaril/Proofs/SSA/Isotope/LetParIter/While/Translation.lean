module

public import Silmaril.SSA.Isotope.LetParIter.While.Translation.Defs

public section

namespace Silmaril.Isotope.LetParIter.While.Proofs

open Silmaril.Semantics.While.Syntax Isotope.Semantics

universe u v

variable {A : Type u} {G : Type v} {m : Type → Type} [Monad m] [Elgot.Iterate m]
  (a : A → m Unit) (g : G → m Test) (P : Parallel.ParOp m)
  {n : Nat} (β : BoundCtx Code n) (γ : FreeEnv Value Closed) (ρ : BoundEnv Value β)

theorem lower_toPar (c : Cmd A G) :
    lowerPar c.toPar β = includeNative (lower c β) := by
  induction c generalizing n with
  | skip | atom => rfl
  | seq l r hl hr =>
    change (⟨_, .let₁ (lowerPar l.toPar β).2 (lowerPar r.toPar (.snoc β unit)).2⟩ :
      Mixed A G β unit) = _
    rw [hl, hr]
    rfl
  | ite b l r hl hr =>
    change (⟨_, .case (h := hasCase) (.op (f := Instr.guard b) .unit)
      (lowerPar r.toPar (.snoc β unit)).2 (lowerPar l.toPar (.snoc β unit)).2⟩ :
      Mixed A G β unit) = _
    rw [hl, hr]
    rfl
  | whileDo b l hl =>
    change (⟨_, .iter (h := rfl) .unit
      (mixedStep b (lowerPar l.toPar (.snoc (.snoc β unit) unit))).2⟩ :
      Mixed A G β unit) = _
    rw [hl]
    rfl

variable [LawfulMonad m]

private theorem loop_correct (b : m Test) (x : m Unit) (k : Unit → Test → m Test)
    (stop : ∀ i j, k i (.inl j) = pure (.inl ()))
    (more : ∀ i j, k i (.inr j) = x >>= fun _ => pure (.inr ())) :
    (pure () >>= Elgot.iter (fun i : Unit =>
      ((pure () >>= fun _ => b) >>= k i) >>= pure)) = loop b x := by
  simp only [pure_bind, bind_pure, loop]
  congr 1
  funext i
  exact bind_congr fun t => by cases t <;> first | apply stop | apply more

theorem lowerPar_correct (c : PCmd A G) :
    (lowerPar c β).2.denote Value (model a g) P (iterControl Value m) γ ρ = evalPar a g P c := by
  induction c generalizing n with
  | skip => rfl
  | atom x => exact pure_bind () (fun _ => a x)
  | seq l r hl hr =>
      exact congrArg₂ (fun x k => x >>= k) (hl β ρ) (funext fun x => hr _ (ρ.snoc x))
  | ite b l r hl hr =>
      refine congrArg₂ (fun x k => x >>= k) (pure_bind () (fun _ => g b)) ?_
      funext t
      cases t with
      | inl x => exact hr _ (ρ.snoc x)
      | inr x => exact hl _ (ρ.snoc x)
  | par l r hl hr =>
      change ((P ((lowerPar l β).2.denote Value (model a g) P (iterControl Value m) γ ρ)
        ((lowerPar r β).2.denote Value (model a g) P (iterControl Value m) γ ρ) >>= pure)
          >>= fun _ => pure ()) = _
      rw [hl, hr, bind_pure]
      rfl
  | whileDo b l hl =>
      refine loop_correct (g b) (evalPar a g P l) _ ?_ ?_
      · exact fun _ _ => pure_bind () (fun _ => pure (Sum.inl () : Test))
      · exact fun i j => congrArg (fun y => y >>= fun _ => pure (Sum.inr () : Test))
          (hl ((β.snoc unit).snoc unit) ((ρ.snoc (A := unit) i).snoc j))

theorem lower_correct (c : Cmd A G) :
    (lower c β).2.denote Value (model a g) γ ρ = eval a g c := by
  induction c generalizing n with
  | skip => rfl
  | atom x => exact pure_bind () (fun _ => a x)
  | seq l r hl hr =>
      exact congrArg₂ (fun x k => x >>= k) (hl β ρ) (funext fun x => hr _ (ρ.snoc x))
  | ite b l r hl hr =>
      refine congrArg₂ (fun x k => x >>= k) (pure_bind () (fun _ => g b)) ?_
      funext t
      cases t with
      | inl x => exact hr _ (ρ.snoc x)
      | inr x => exact hl _ (ρ.snoc x)
  | whileDo b l hl =>
      refine loop_correct (g b) (eval a g l) _ ?_ ?_
      · exact fun _ _ => pure_bind () (fun _ => pure (Sum.inl () : Test))
      · exact fun i j => congrArg (fun y => y >>= fun _ => pure (Sum.inr () : Test))
          (hl ((β.snoc unit).snoc unit) ((ρ.snoc (A := unit) i).snoc j))

end Silmaril.Isotope.LetParIter.While.Proofs
