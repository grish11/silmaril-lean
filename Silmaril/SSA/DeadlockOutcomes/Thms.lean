module

public import Silmaril.SSA.DeadlockOutcomes.Defs
public import Silmaril.SSA.ClosedPoolSafety.Thms
import Silmaril.Proofs.SSA.DeadlockOutcomes.Closed

/-!
# Deadlock-sensitive observations of Neel Krishnaswami’s SSA scheduler
-/

public section

universe u

namespace SSA.DeadlockOutcomes

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {R : Type u} {O O' O'' : Set (Outcome R)}

theorem below_refl (O : Set (Outcome R)) : Below O O :=
  ⟨fun _ h _ => h, id⟩

theorem below_trans (h : Below O O') (k : Below O' O'') : Below O O'' :=
  ⟨fun a ha hn => k.1 a (h.1 a ha hn) hn, fun hd => h.2 (k.2 hd)⟩

/-- Both readings of refinement induce the same equality. -/
theorem below_both_iff : Below O O' ∧ Below O' O ↔ O = O' :=
  Proofs.below_both_iff

/-- The alternative order puts a pool with only blocked runs below every pool. -/
theorem deadlock_below (O : Set (Outcome R)) : Below {.deadlock} O :=
  ⟨fun _ h hn => (hn h).elim, fun _ => rfl⟩

/-- On fault-free programs the missing observation is exactly possible deadlock. -/
theorem eq_iff_legacy (hf : .fault ∉ O) (hf' : .fault ∉ O') :
    O = O' ↔ legacy O = legacy O' ∧ (.deadlock ∈ O ↔ .deadlock ∈ O') :=
  Proofs.eq_iff_legacy hf hf'

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {σ : St 𝔸 S X} {w : W} {c : Tree S.R X}
  {P : Set W} {Q : Set (X × W)}

/-- Forgetting blocked runs and masking faults recovers the pinned semantics, even on faults. -/
theorem legacy_outcomes : legacy (outcomes M c w) = M.out c w :=
  Proofs.legacy_outcomes

/-- Adequacy at all four tags, with exits compared up to renaming. -/
theorem outcomes_run (hE : M.Equivariant) :
    outcomes M.withSched (run σ) w = pool M σ w :=
  Proofs.outcomes_run hE

theorem legacy_pool (hE : M.Equivariant) : legacy (pool M σ w) = M.withSched.out (run σ) w := by
  rw [← outcomes_run hE, legacy_outcomes]

/-- Progress ensures that even a pool with no legacy outcome has an observation. -/
theorem pool_nonempty (hE : M.Equivariant) (hI : M.NoInvent) :
    (pool M σ w).Nonempty :=
  Proofs.pool_nonempty hE hI

theorem legacy_empty_iff (hE : M.Equivariant) (hI : M.NoInvent) :
    M.withSched.out (run σ) w = some ∅ ↔ pool M σ w = {.deadlock} :=
  Proofs.legacy_empty_iff hE hI

/-- Partial correctness allows both infinite and blocked runs. -/
theorem triple_iff :
    M.Triple c P Q ↔ ∀ h ∈ P, ∀ g w, Join h g w →
      outcomes M c w ⊆ insert .deadlock (insert .diverge (framed Q g)) :=
  Proofs.triple_iff

/-- Adding nonblocking to partial correctness still admits divergence. -/
theorem partial_nb_iff :
    (M.Triple c P Q ∧ ∀ h ∈ P, ∀ g w, Join h g w → ¬ M.Blocked c w) ↔
      ∀ h ∈ P, ∀ g w, Join h g w → outcomes M c w ⊆ insert .diverge (framed Q g) :=
  Proofs.partial_nb_iff

/-- Total correctness requires a framed exit at every observation. -/
theorem tripleTotal_iff :
    M.TripleTotal c P Q ↔ ∀ h ∈ P, ∀ g w, Join h g w → outcomes M c w ⊆ framed Q g :=
  Proofs.tripleTotal_iff

/-- The operational total triple has a nonvacuous characterization on the pool. -/
theorem pool_total_iff (hE : M.Equivariant) (hI : M.NoInvent) :
    M.withSched.TripleTotal (run σ) P Q ↔ ∀ h ∈ P, ∀ g w, Join h g w →
      (pool M σ w).Nonempty ∧ pool M σ w ⊆ framed Q g :=
  Proofs.pool_total_iff hE hI

end SSA.DeadlockOutcomes
