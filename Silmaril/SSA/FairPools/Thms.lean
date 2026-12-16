module

public import Silmaril.SSA.FairPools.Defs
import Silmaril.Proofs.SSA.FairPools.Scheduling
import Silmaril.Proofs.SSA.FairPools.Realization
import Silmaril.Proofs.SSA.FairPools.Growth

/-!
# Fair growing pools in Neel Krishnaswami's concurrent SSA

Stage 9 of *ssa-v2*, `notes/lab-assertions-fork.md` §§4, 7.
See `docs/projects/ssa-fair-pools.md` for hypotheses and attribution.
-/

public section

namespace SSA.FairPools

variable {ι : Type*} {E : ℕ → ι → Prop} {a : ℕ → ι}

theorem Strong.weak (h : Strong E a) : Weak E a :=
  fun i n he => h i (fun k => ⟨max k n, le_max_left _ _, he _ (le_max_right _ _)⟩) n

variable [DecidableEq ι] {P F : ℕ → Finset ι} {m : Mode}

/-- The deadline scheduler is fair for arbitrarily growing and shrinking enabled sets. -/
theorem Scheduled.fair (hs : Scheduled m F a) : m.fair (fun n i => i ∈ F n) a :=
  Proofs.scheduled_fair hs

/-- Ageing only enabled threads still gives weak fairness in a growing pool. -/
theorem Ageing.weak {z : ℕ → ι → ℤ} (hs : Ageing P F a z) : Weak (fun n i => i ∈ F n) a :=
  Proofs.ageing_weak hs

/-- Both forms of fairness have exact operational characterizations,
without a bound on the population or the number of turns. -/
theorem scheduled_iff : Scheduled m F a ↔ (∀ n, a n ∈ F n) ∧ m.fair (fun n i => i ∈ F n) a :=
  ⟨fun h => ⟨fun n => (h.choose_spec n).1.1, h.fair⟩,
    fun ⟨ha, hf⟩ => Proofs.fair_scheduled ha hf⟩

/-- One newcomer per turn suffices for starvation under enabled-only
ageing. This is a counterexample on availability traces. -/
theorem ageing_starvation :
    ∃ a z, Ageing (fun n => Finset.range (n + 2)) growing a z ∧
      Often (fun n => 0 ∈ growing n) ∧ (∀ n, a n ≠ 0) :=
  Proofs.starvation

end SSA.FairPools
