module

public import Silmaril.SSA.TypedCompleteness.ChainEquations.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Complete

/-!
# Typed C2 for Neel Krishnaswami's SSA allocation chains

New proofs for *ssa-v2*, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.TypedCompleteness.ChainEquations

open Nom Ref SSA.Std HeapTypicality
open Chains (Chain)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}
  {r s : RTm (model N) Γ (.arr A) .reg}
  {L : LTyR (model N) Γ (.arr A)} {P : Assn (model N) Γ} {ε δ : Fx}

/-- Equality of nominal outcomes on any one heap is equivalent to producing
the same return and fresh heap from scratch at these parameters. -/
theorem match_iff (hr : Chain r) (hs : Chain s) (γ : (model N).env Γ) (w : Heap N) :
    Match r s γ ↔ (model N).M.out (r.den γ) w = (model N).M.out (s.den γ) w :=
  Proofs.match_iff hr hs γ w

/-- Supply one common representative per admitted environment, with arbitrary
choice of how the two chains match their cells. -/
theorem derive (hr : Chain r) (hs : Chain s)
    (tr : Der (specs N) (effects N) (.reg .part L r P ε))
    (ts : Der (specs N) (effects N) (.reg .part L s P δ))
    (h : ∀ γ, (P.sat γ).Nonempty → Match r s γ) :
    Der (specs N) (effects N) (.eqReg L r s P) :=
  Proofs.derive hr hs tr ts h

/-- Typed C2 for any two direct chains. No size bound or postcondition closure. -/
theorem typed_iff (hr : Chain r) (hs : Chain s)
    (tr : Der (specs N) (effects N) (.reg .part L r P ε))
    (ts : Der (specs N) (effects N) (.reg .part L s P δ)) :
    EqReg L r s P ↔ Der (specs N) (effects N) (.eqReg L r s P) :=
  Proofs.typed_iff hr hs tr ts

/-- Exact characterization without any derivability premise. Both numerical
typing tests and agreement by a shared representative are necessary. -/
theorem equation_iff (hr : Chain r) (hs : Chain s) :
    Der (specs N) (effects N) (.eqReg L r s P) ↔
      Chains.Uniform L r P ∧ Chains.Uniform L s P ∧ (∀ γ, (P.sat γ).Nonempty → Match r s γ) :=
  Proofs.equation_iff hr hs

/-- Semantic validity alone suffices with bounded support outside the input domain. -/
theorem support_iff (hr : Chain r) (hs : Chain s) {k : ℕ}
    (hk : ∀ γ w, w ∈ P.sat γ → ((supp γ ∪ supp w) \ w.dom).card ≤ k) :
    EqReg L r s P ↔ Der (specs N) (effects N) (.eqReg L r s P) :=
  Proofs.support_iff hr hs hk

end SSA.TypedCompleteness.ChainEquations
