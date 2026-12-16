module

public import Silmaril.SSA.SpawnLaws.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

attribute [local instance] Machine.instNominalPUnit

variable (s : M.Sched) {D B : Finset 𝔸} {c c' : Tree S.R X} {d d' : Tree S.R Y} {w w' : W}

private theorem now {a : S.Act} {κ : S.R a → Tree S.R X}
    (h : M.step a w = none) : M.Faults (Tree.node a κ) w :=
  ⟨_, _, a, κ, .refl _ _, rfl, h⟩

private theorem inter_now (g : Known D c d w) (h : AtFault M c d w) :
    M.Faults (s.inter c d) w := by
  rcases h with ⟨a, κ, rfl, hf⟩ | ⟨a, κ, rfl, hf⟩
  · by_cases hd : ∃ y, d = Tree.ret y
    · obtain ⟨y, rfl⟩ := hd
      rw [s.inter_ret_right, Tree.bind_node]
      exact now hf
    push Not at hd
    refine Halts.step (s.step_left (fun x => (Tree.ret_ne_node x a κ).symm) hd (g.inter s) w) ?_
    rw [s.interL_node]
    exact now hf
  · by_cases hc : ∃ x, c = Tree.ret x
    · obtain ⟨x, rfl⟩ := hc
      rw [s.inter_ret_left, Tree.bind_node]
      exact now hf
    push Not at hc
    refine Halts.step (s.step_right hc (fun y => (Tree.ret_ne_node y a κ).symm) (g.inter s) w) ?_
    rw [s.interR_node]
    exact now hf

private theorem race_now (g : Known D c d w) (h : AtFault M c d w) (hd : ∀ y, d ≠ Tree.ret y) :
    M.Faults (s.race c d) w := by
  rcases h with ⟨a, κ, rfl, hf⟩ | ⟨a, κ, rfl, hf⟩
  · refine Halts.step (s.race_step_left (fun x => (Tree.ret_ne_node x a κ).symm) hd (g.race s) w) ?_
    rw [s.raceL_node]
    exact now hf
  · by_cases hc : ∃ x, c = Tree.ret x
    · obtain ⟨x, rfl⟩ := hc
      rw [s.race_ret_left, Tree.bind_node]
      exact now hf
    push Not at hc
    refine Halts.step (s.race_step_right hc hd (g.race s) w) ?_
    rw [s.raceR_node]
    exact now hf

-- A selected thread takes its step directly if the other has returned.
-- Otherwise it takes one empty-name scheduler step first.
theorem inter_step (g : Known D c d w) (h : M.PStep c d w B c' d' w') (apart : Disjoint B D) :
    M.Step (s.inter c d) w B (s.inter c' d') w' ∨
      ∃ e, M.Step (s.inter c d) w ∅ e w ∧ M.Step e w B (s.inter c' d') w' := by
  cases h with
  | left h =>
    by_cases hd : ∃ y, d = Tree.ret y
    · obtain ⟨y, rfl⟩ := hd
      exact .inl (s.step_ret_right g h apart)
    push Not at hd
    have hc : ∀ x, c ≠ Tree.ret x := fun _ eq => M.not_step_ret (eq ▸ h)
    exact .inr ⟨_, s.step_left hc hd (g.inter s) w, s.step_interL h (g.interL s) apart⟩
  | right h =>
    by_cases hc : ∃ x, c = Tree.ret x
    · obtain ⟨x, rfl⟩ := hc
      exact .inl (s.step_ret_left g h apart)
    push Not at hc
    have hd : ∀ y, d ≠ Tree.ret y := fun _ eq => M.not_step_ret (eq ▸ h)
    exact .inr ⟨_, s.step_right hc hd (g.inter s) w, s.step_interR h (g.interR s) apart⟩

private theorem inter_back (hI : M.NoInvent) (hr : M.PReaches D c d w c' d' w')
    (g : Known D c d w) (hf : AtFault M c' d' w') : M.Faults (s.inter c d) w := by
  induction hr with
  | refl => exact inter_now s g hf
  | step hs hb _ ih =>
    have next := ih (by cases hs with
      | left hs => exact g.left hI hs
      | right hs => exact g.right hI hs) hf
    rcases inter_step s g hs hb with step | ⟨_, choose, step⟩
    · exact Halts.step step next
    · exact Halts.step choose (Halts.step step next)

private theorem race_back (hI : M.NoInvent) (hr : M.PReaches D c d w c' d' w')
    (g : Known D c d w) (hf : AtFault M c' d' w') (live : ∀ y, d' ≠ Tree.ret y) :
    (∀ y, d ≠ Tree.ret y) ∧ M.Faults (s.race c d) w := by
  induction hr with
  | refl => exact ⟨live, race_now s g hf live⟩
  | @step D c _ _ d _ _ w _ _ B hs hb _ ih =>
    cases hs with
    | left hs =>
      obtain ⟨hd, next⟩ := ih (g.left hI hs) hf live
      have hc : ∀ x, c ≠ Tree.ret x := fun _ eq => M.not_step_ret (eq ▸ hs)
      exact ⟨hd, Halts.step (s.race_step_left hc hd (g.race s) w)
        (Halts.step (hs.side (g.raceL s) hb) next)⟩
    | right hs =>
      obtain ⟨_, next⟩ := ih (g.right hI hs) hf live
      have hd : ∀ y, d ≠ Tree.ret y := fun _ eq => M.not_step_ret (eq ▸ hs)
      refine ⟨hd, ?_⟩
      by_cases hc : ∃ x, c = Tree.ret x
      · obtain ⟨x, rfl⟩ := hc
        exact Halts.step (s.race_step_ret_left g hs hb) next
      push Not at hc
      exact Halts.step (s.race_step_right hc hd (g.race s) w)
        (Halts.step (hs.side (g.raceR s) hb) next)

theorem faults_inter_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w) :
    M.Faults (s.inter c d) w ↔ PoolFault M false D c d w := by
  constructor
  · intro h
    by_contra no
    apply s.not_faults_inter hE hI g _ h
    intro e f v hr
    have safe : ¬ AtFault M e f v := fun hf => no ⟨_, _, _, hr, by simp, hf⟩
    exact ⟨fun a κ eq bad => safe (.inl ⟨a, κ, eq, bad⟩),
      fun a κ eq bad => safe (.inr ⟨a, κ, eq, bad⟩)⟩
  · rintro ⟨_, _, _, hr, _, hf⟩
    exact inter_back s hI hr g hf

theorem faults_race_iff (hE : M.Equivariant) (hI : M.NoInvent) (g : Known D c d w) :
    M.Faults (s.race c d) w ↔ PoolFault M true D c d w := by
  constructor
  · intro h
    by_contra no
    apply s.not_faults_race hE hI g _ h
    intro e f v hr live
    have safe : ¬ AtFault M e f v := fun hf => no ⟨_, _, _, hr, fun _ => live, hf⟩
    exact ⟨fun a κ eq bad => safe (.inl ⟨a, κ, eq, bad⟩),
      fun a κ eq bad => safe (.inr ⟨a, κ, eq, bad⟩)⟩
  · rintro ⟨_, _, _, hr, hd, hf⟩
    exact (race_back s hI hr g hf (hd rfl)).2

end Silmaril.SSA.SpawnLaws.Proofs
