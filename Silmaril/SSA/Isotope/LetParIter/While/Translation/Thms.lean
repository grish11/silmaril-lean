module

public import Silmaril.SSA.Isotope.LetParIter.While.Translation.Defs
import Silmaril.Proofs.SSA.Isotope.LetParIter.While.Translation

/-! # Correctness and compatibility of the shared WHILE folds -/

public section

namespace Silmaril.Isotope.LetParIter.While

open Silmaril.Semantics.While.Syntax Isotope.Semantics

universe u v

variable {A : Type u} {G : Type v} {m : Type → Type} [Monad m] [Elgot.Iterate m]
  (a : A → m Unit) (g : G → m Test) (P : Parallel.ParOp m)
  {n : Nat} (β : BoundCtx Code n) (γ : FreeEnv Value Closed) (ρ : BoundEnv Value β)

/-- Inclusion preserves the actual term and its exact derivation under every binder. -/
theorem lower_toPar (c : Cmd A G) :
    lowerPar c.toPar β = includeNative (lower c β) :=
  Proofs.lower_toPar β c

theorem eval_toPar (c : Cmd A G) : evalPar a g P c.toPar = eval a g c :=
  Cmd.fold_toPar _ _ _ _ _ _ c

/-- The native compiler needs neither a parallel product nor any iteration law. -/
theorem lower_correct [LawfulMonad m] (c : Cmd A G) :
    (lower c β).2.denote Value (model a g) γ ρ = eval a g c :=
  Proofs.lower_correct a g β γ ρ c

/-- No product law is needed to interpret the compiler's ordered join. -/
theorem lowerPar_correct [LawfulMonad m] (c : PCmd A G) :
    (lowerPar c β).2.denote Value (model a g) P (iterControl Value m) γ ρ = evalPar a g P c :=
  Proofs.lowerPar_correct a g P β γ ρ c

section Iteration

variable [LawfulMonad m] [Elgot.LawfulElgotMonad m]

theorem eval_unfold (b : G) (c : Cmd A G) :
    eval a g (.whileDo b c) = eval a g (.ite b (.seq c (.whileDo b c)) .skip) :=
  loop_unfold (g b) (eval a g c)

theorem evalPar_unfold (b : G) (c : PCmd A G) :
    evalPar a g P (.whileDo b c) = evalPar a g P (.ite b (.seq c (.whileDo b c)) .skip) :=
  loop_unfold (g b) (evalPar a g P c)

end Iteration

variable {r : Type → Type} [Monad r] [Elgot.Iterate r] (e : Elgot.Embedding m r)

theorem map_eval (c : Cmd A G) :
    e.map (eval a g c) = eval (e.map ∘ a) (e.map ∘ g) c := by
  induction c <;> simp only [eval, Cmd.fold, Function.comp_apply, e.map_pure,
    map_seq, map_branch, map_loop, *] at *

theorem map_evalPar (Q : Parallel.ParOp r)
    (h : ∀ x y : m Unit, e.map (P x y) = Q (e.map x) (e.map y)) (c : PCmd A G) :
    e.map (evalPar a g P c) = evalPar (e.map ∘ a) (e.map ∘ g) Q c := by
  have hf := fun x y => map_fork e P Q x y (h x y)
  induction c <;> simp only [evalPar, PCmd.fold, Function.comp_apply, e.map_pure,
    map_seq, map_branch, map_loop, *] at *

end Silmaril.Isotope.LetParIter.While
