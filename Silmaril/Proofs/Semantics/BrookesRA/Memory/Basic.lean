module

public import Silmaril.Semantics.BrookesRA.Memory.Defs

public section

namespace Silmaril.Semantics.BrookesRA.Proofs

variable {L V : Type} {a b : View L} {μ : Memory L V} {n e : Message L V}

theorem initial_down (h : Initial a μ) : down a μ := by
  intro l
  obtain ⟨n, ⟨hn, hl⟩, _⟩ := h.unique l
  exact ⟨n, hn, hl, by simp [points, Message.time, h.shared n hn], (h.shared n hn).le⟩

theorem initial_wellFormed (h : Initial a μ) : WellFormed μ := by
  refine ⟨h.nonempty, h.valid, ?_, ?_, ?_⟩
  · intro n hn e he hne
    left
    intro hl
    exact hne ((h.unique e.loc).unique ⟨hn, hl⟩ ⟨he, rfl⟩)
  · intro n hn
    rw [h.shared n hn]
    exact initial_down h
  · intro n cycle e he hl
    have hn : n ∈ μ := by
      cases cycle with
      | single step => exact step.1
      | tail _ step => exact step.2.1
    rw [(h.unique n.loc).unique ⟨he, hl⟩ ⟨hn, rfl⟩]

theorem same_time (h : WellFormed μ) (hn : n ∈ μ) (he : e ∈ μ)
    (hl : n.loc = e.loc) (ht : n.time = e.time) : n = e := by
  by_contra hne
  rcases h.scattered n hn e he hne with diff | before | after
  · exact diff hl
  · exact (not_le_of_gt (h.valid e he)) (ht ▸ before)
  · exact (not_le_of_gt (h.valid n hn)) (ht.symm ▸ after)

theorem pointed_le (h : WellFormed μ) (ha : down a μ) (hn : n ∈ μ)
    (hp : points a n) : n.view ≤ a := by
  obtain ⟨e, he, hl, ht, hv⟩ := ha n.loc
  unfold points at ht hp
  rw [hl, hp] at ht
  rw [same_time h hn he hl.symm ht]
  exact hv

/-- Proposition 6.5(1), also for the empty path. -/
theorem path_le (h : WellFormed μ) (path : Relation.ReflTransGen (edge μ) n e) :
    e.view ≤ n.view := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih =>
    exact le_trans (pointed_le h (h.causal _ step.1) step.2.1 step.2.2.2) ih

/-- Joining the children of a fork or acquiring a release keeps pointers downward. -/
theorem join_down (ha : down a μ) (hb : down b μ) : down (join a b) μ := by
  intro l
  rcases le_total (a l) (b l) with h | h
  · obtain ⟨n, hn, hl, hp, hv⟩ := hb l
    refine ⟨n, hn, hl, ?_, fun i => (hv i).trans (le_max_right _ _)⟩
    simpa [points, join, hl, max_eq_right h] using hp
  · obtain ⟨n, hn, hl, hp, hv⟩ := ha l
    refine ⟨n, hn, hl, ?_, fun i => (hv i).trans (le_max_left _ _)⟩
    simpa [points, join, hl, max_eq_left h] using hp

end Silmaril.Semantics.BrookesRA.Proofs
