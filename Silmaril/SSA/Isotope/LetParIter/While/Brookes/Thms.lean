module

public import Silmaril.SSA.Isotope.LetParIter.While.Brookes.Defs
import Silmaril.Proofs.SSA.Isotope.LetParIter.While.Brookes

/-! # Equality of finite Brookes behaviors for the WHILE folds and typed compilers -/

public section

namespace Silmaril.Isotope.LetParIter.While.Brookes

open Silmaril.Semantics.Brookes (Behavior Command)
open Silmaril.Semantics.While.Syntax (Cmd PCmd)
open Silmaril.Semantics.While.Brookes (denotePar denotePar_toPar)
open Isotope.Semantics (FreeEnv BoundEnv)

universe u v

variable {A : Type u} {G : Type v} {Store : Type}
  (atom : A → Command Store) (guard : G → Behavior Store Bool)

/-- Equality includes all open words, for arbitrary nesting of loops and forks. -/
theorem evalPar_eq_denotePar (c : PCmd A G) :
    evalPar atom (encodeGuard ∘ guard) (Behavior.parallelPairing Store).pair c =
      denotePar atom guard c :=
  Proofs.evalPar_eq_denotePar atom guard c

theorem eval_eq_denote (c : Cmd A G) :
    eval atom (encodeGuard ∘ guard) c = Silmaril.Semantics.While.Brookes.denote atom guard c := by
  rw [← eval_toPar atom (encodeGuard ∘ guard) (Behavior.parallelPairing Store).pair,
    evalPar_eq_denotePar, denotePar_toPar]

variable {n : Nat} (β : BoundCtx Code n) (γ : FreeEnv Value Closed) (ρ : BoundEnv Value β)

/-- The typed native term keeps the complete behavior under every binder. -/
theorem lower_eq_denote (c : Cmd A G) :
    (lower c β).2.denote Value (model atom (encodeGuard ∘ guard)) γ ρ =
      Silmaril.Semantics.While.Brookes.denote atom guard c :=
  (lower_correct atom _ β γ ρ c).trans (eval_eq_denote atom guard c)

/-- The typed parallel term pairs by saturated shuffle and discards only the tuple. -/
theorem lowerPar_eq_denotePar (c : PCmd A G) :
    (lowerPar c β).2.denote Value (model atom (encodeGuard ∘ guard))
      (Behavior.parallelPairing Store).pair (iterControl Value (Behavior Store)) γ ρ =
      denotePar atom guard c :=
  (lowerPar_correct atom _ _ β γ ρ c).trans (evalPar_eq_denotePar atom guard c)

/-- A generated native equation at closed endpoints preserves the full behavior. -/
theorem denote_sound {c d : Cmd A G}
    (h : LetIter.LocallyNameless.Equiv false Closed .nil (lower c .nil).1 (lower d .nil).1 unit) :
    Silmaril.Semantics.While.Brookes.denote atom guard c =
      Silmaril.Semantics.While.Brookes.denote atom guard d := by
  rw [← eval_eq_denote, ← eval_eq_denote]
  exact eval_sound atom (encodeGuard ∘ guard) h

/-- For the mixed theory the premise relates the two compiled typing witnesses. -/
theorem denotePar_sound {c d : PCmd A G}
    (h : LetParIter.Equiv false Closed (lowerPar c .nil).2 (lowerPar d .nil).2) :
    denotePar atom guard c = denotePar atom guard d := by
  rw [← evalPar_eq_denotePar, ← evalPar_eq_denotePar]
  exact evalPar_sound atom (encodeGuard ∘ guard) (Behavior.parallelPairing Store) h

end Silmaril.Isotope.LetParIter.While.Brookes
