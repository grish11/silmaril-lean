module

public import Silmaril.SSA.Isotope.LetParIter.While.Equations.Defs
import Silmaril.Proofs.SSA.Isotope.LetParIter.While.Equations

/-! # WHILE in the generated Isotope theories -/

public section

namespace Silmaril.Isotope.LetParIter.While

open Silmaril.Semantics.While.Syntax

universe u v

variable {A : Type u} {G : Type v} {n : Nat} (β : BoundCtx Code n)

/-- No purity assumption on the guard or the body. -/
theorem generated_unfold (b : G) (c : Cmd A G) :
    LetIter.LocallyNameless.Equiv false Closed β (lower (.whileDo b c) β).1
      (unroll b c β).1 unit :=
  LetIter.LocallyNameless.Equiv.fixpoint .unit
    (nativeStep b (lower c ((β.snoc unit).snoc unit))).2.toHasType

/-- Fixpoint is a generator even when the body contains parallel subterms. -/
theorem generatedPar_unfold (b : G) (c : PCmd A G) :
    LetParIter.Equiv false Closed (lowerPar (.whileDo b c) β).2 (unrollPar b c β).2 :=
  .iterFixpoint .unit (mixedStep b (lowerPar c ((β.snoc unit).snoc unit))).2

/-- Substituting a test in the loop requires an equation at the loop-state
binder. The body equation is under the additional case binder. -/
theorem generated_loop_congr {b b' : G} {c c' : Cmd A G}
    (hg : LetIter.LocallyNameless.Equiv false Closed (β.snoc unit)
      (.op (Instr.guard (A := A) b) .unit) (.op (Instr.guard b') .unit) (coprod unit unit))
    (hc : LetIter.LocallyNameless.Equiv false Closed ((β.snoc unit).snoc unit)
      (lower c ((β.snoc unit).snoc unit)).1 (lower c' ((β.snoc unit).snoc unit)).1 unit) :
    LetIter.LocallyNameless.Equiv false Closed β
      (lower (.whileDo b c) β).1 (lower (.whileDo b' c') β).1 unit :=
  .iter (.refl .unit) (.case hg (.inl (.refl .unit)) (.inr hc))

theorem generatedPar_loop_congr {b b' : G} {c c' : PCmd A G}
    (hg : LetParIter.Equiv false Closed (β := β.snoc unit)
      (.op (f := Instr.guard (A := A) b) .unit) (.op (f := Instr.guard b') .unit))
    (hc : LetParIter.Equiv false Closed
      (lowerPar c ((β.snoc unit).snoc unit)).2 (lowerPar c' ((β.snoc unit).snoc unit)).2) :
    LetParIter.Equiv false Closed (lowerPar (.whileDo b c) β).2 (lowerPar (.whileDo b' c') β).2 :=
  .iter (.refl .unit) (.case hg (.inl (.refl .unit)) (.inr hc))

variable {m : Type → Type} [Monad m] [LawfulMonad m] [Elgot.Iterate m]
  [Elgot.LawfulElgotMonad m] (a : A → m Unit) (g : G → m Test)

/-- All leaves are annotated effectful, so bottom-effect purity is vacuous. -/
theorem eval_sound {c d : Cmd A G}
    (h : LetIter.LocallyNameless.Equiv false Closed .nil (lower c .nil).1 (lower d .nil).1 unit) :
    eval a g c = eval a g d :=
  Proofs.eval_sound a g h

/-- The generated mixed congruence compares the two actual typing witnesses.
Here the monadic product must also satisfy the pairing laws. -/
theorem evalPar_sound (P : Elgot.ParallelPairing m) {c d : PCmd A G}
    (h : LetParIter.Equiv false Closed (lowerPar c .nil).2 (lowerPar d .nil).2) :
    evalPar a g P.pair c = evalPar a g P.pair d :=
  Proofs.evalPar_sound a g P h

end Silmaril.Isotope.LetParIter.While
