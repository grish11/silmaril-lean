module

public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Parallel.Tests

/-! # Open pool tests for Neel Krishnaswami’s parallel §6.3 -/

public section

namespace SSA.ContextsComparison.Parallel
open Nom Heap GhostHeap InhalePar SepAlg Machine
open scoped ProdAlg Pointwise
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {l m : 𝔸} {D : Finset 𝔸}

variable {F : Type} [Nominal 𝔸 F] {sem : F → Set (Part 𝔸 (Heap 𝔸) F)}

/-- In the older two-thread heap model the two tests agree in every fixed
frame. Embedded into the pinned run-token pools they fail even forward
refinement with no initial tokens. -/
theorem tests (hl : l ∈ D) (hm : m ∈ D) (hne : l ≠ m)
    (eqv : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) :
    (HM 𝔸).Agree (c1 l m) (c1' l m) {emp} ∧
    ¬ Pool.Le (HM 𝔸) sem D (c1 l m).thrF (c1' l m).thrF (emp, emp) :=
  Proofs.tests hl hm hne eqv

end SSA.ContextsComparison.Parallel
