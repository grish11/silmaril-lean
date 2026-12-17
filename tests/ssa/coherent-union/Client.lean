module

import Silmaril.SSA.CoherentUnion.Thms

/-! Tests of **Neel Krishnaswami**'s candidate for *ssa-v2*,
`notes/concurrent/total-runs.md` §4 (O1)(c) at
`95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.Pool.CoherentUnion

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds Example
open scoped Pointwise ProdAlg

-- Both cases use exactly the same region and exit assertion.
example (ℓ a : ℕ) (s : Finset ℕ) :
    let c := (n1L (𝔸 := ℕ)).den (((), a), ℓ)
    Uniform (post ℓ) s c {whole ℓ} ∧ Uniform (post ℓ) s c {share ℓ} ∧
    Pointwise (post ℓ) s c ({whole ℓ} ∪ {share ℓ}) ∧
    ¬ Uniform (post ℓ) s c ({whole ℓ} ∪ {share ℓ}) := by
  rw [subject_den]
  exact counterexample ℓ s

-- Check obligation tokens, precision, an inhabitant and actual fitting starts.
example (ℓ : ℕ) (D : Finset ℕ) :
    (whole ℓ).2.Allows 0 ∅ ∧ (share ℓ).2.Allows 1 ∅ ∧
    Precise T.sem R ∧ T.sem R = {(emp, FMap.empty, FMap.empty, FMap.empty)} ∧ T.lvl R = 0 ∧
    ∀ q ∈ post ℓ (), HeldInv T.lvl q.1 ∅ ∧ HasStart (model ℕ).sig ((model ℕ).lab K) T.sem D q.1 := by
  refine ⟨Obs.allows_self .., Obs.allows_self .., thr_precise R, rfl, rfl, ?_⟩
  intro q mem
  obtain ⟨hi, fit⟩ := entries ℓ D q mem
  rcases mem with h | h
  · obtain rfl : q = whole ℓ := h
    exact ⟨hi 0 ∅ (Obs.allows_self ..), fit⟩
  · obtain rfl : q = share ℓ := h
    exact ⟨hi 1 ∅ (Obs.allows_self ..), fit⟩

-- At a single reservation, the two bounds exist and *every* joint bound fails.
example {ℓ : ℕ} {D : Finset ℕ} (key : ℓ ∈ D) :
    Bounds (post ℓ) D (cycle ℓ) (Tree.ret ()) (whole ℓ) ∧
    Bounds (post ℓ) D (cycle ℓ) (cycle ℓ) (share ℓ) ∧
    ¬ ∃ b, Bounds (post ℓ) D (cycle ℓ) b (whole ℓ) ∧
      Bounds (post ℓ) D (cycle ℓ) b (share ℓ) := by
  refine ⟨whole_bound key (.inl rfl), share_bound key (.inr rfl), ?_⟩
  rintro ⟨b, both⟩
  exact no_common ℓ D (post ℓ) b both

-- Control: raise the whole-lock ceiling to one and allow its new
-- token on exit. The cycle itself now works on both holdings.
example {ℓ : ℕ} {D : Finset ℕ} (key : ℓ ∈ D) (P : PostL T K)
    (full : ((whole ℓ).1, Obs.obs 1 ∅) ∈ P ()) (part : share ℓ ∈ P ()) :
    Bounds P D (cycle ℓ) (cycle ℓ) ((whole ℓ).1, Obs.obs 1 ∅) ∧
    Bounds P D (cycle ℓ) (cycle ℓ) (share ℓ) := by
  have ok := whole_bound (Post := post ℓ) key (.inl rfl)
  refine ⟨⟨LeR.refl ok.1.valid, ?_⟩, share_bound key part⟩
  intro m O ha
  obtain ⟨rfl, rfl⟩ := Obs.allows_obs.mp ha
  exact cycle_total (cl := LCell.full false R) rfl rfl key ok.1.valid'.sup
    (by change Below 0 1 ∅; simp [Below]) ⟨full, fun _ => rfl⟩

end SSA.Pool.CoherentUnion
