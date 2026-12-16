module

public import Silmaril.SSA.AllocationFreshness.Contract.Thms
import Silmaril.Proofs.SSA.AllocationFreshness.Complete

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.AllocationFreshness

open Nom SepAlg Ref SSA.Std
open Silmaril.SSA.AssertionCompleteness (realize C2 heapStraight neg)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

open HeapTypicality (effects)

variable {P : Assn (model N) Γ} {U : Assn (model N) (.base .loc :: Γ)} {φ : Fx}

/-- A heap of exactly `k` cells can have `k` distinct dangling targets. -/
theorem many_dangling (k : ℕ) :
    ∃ w : Heap N, w.dom.card = k ∧ (w.rng \ w.dom).card = k :=
  Proofs.many_dangling k

/-- No uniform bound for the unreferenced-address post on unrestricted inputs. -/
theorem not_uniform (γ : (model N).env Γ) :
    ¬ Uniform (.top : Assn (model N) Γ) unreferenced :=
  Proofs.not_uniform γ

/-- In the original calculus the allocation cannot even be typed
at this contract in either mode, for any sequential effect algebra. -/
theorem not_typable (γ : (model N).env Γ) {E : EffAlg (model N)} {m : Mode} {ε : E.E Γ} :
    ¬ Der (specs N) E (.reg m (.arr _ unreferenced φ) (realize (model N) direct) .top ε) :=
  Proofs.not_typable γ

/-- No right-hand term works, even with arbitrary labels, loops or
ghost code inside the derivation. This includes the self-equation. -/
theorem not_derivable (γ : (model N).env Γ) {E : EffAlg (model N)}
    {u : RTm (model N) Γ (.arr (.base .loc)) .reg} :
    ¬ Der (specs N) E (.eqReg (.arr _ unreferenced φ) (realize (model N) direct) u .top) :=
  Proofs.not_derivable γ

/-- Distinct, closed, real terms of the four-action loop-free fragment. -/
theorem syntax_pair :
    heapStraight (direct (Γ := [])) ∧ heapStraight (indirect (Γ := [])) ∧
      direct (Γ := []) ≠ indirect :=
  Proofs.syntax_pair

/-- A single equation with valid framed typings and identical outcomes
that has no derivation in the pinned calculus. -/
theorem counterexample (E : EffAlg (model N)) :
    let L := LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one
    let r := realize (model N) (direct (Γ := []))
    let s := realize (model N) (indirect (Γ := []))
    EqReg L r s .top ∧ ¬ Der (specs N) E (.eqReg L r s .top) :=
  Proofs.counterexample E

/-- Negative answer to the public C2 formulation with the original
standard specifications and any sequential effect algebra. -/
theorem not_C2 (E : EffAlg (model N)) : ¬ C2 (specs N) E :=
  Proofs.not_C2 E

end SSA.AllocationFreshness
