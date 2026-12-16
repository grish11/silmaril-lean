module

public import Silmaril.SSA.RAMovingFrame.Thms
public import Silmaril.SSA.SeparationComparison.Frames.Thms
import Silmaril.Proofs.SSA.SeparationComparison.Unrestricted.Temporary

/-! Strengthening Silmaril's RA enumeration counterexamples to equality.
Neel Krishnaswami, *ssa-v2*, concurrent (A3). See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Unrestricted.Proofs
open Nom SepAlg Machine RA Silmaril.SSA.RAMovingFrame

theorem bind_failure :
    let M := raW ℕ Unit
    let c := (Tree.ret () : Tree (raSig ℕ Unit).R Unit)
    let d := temporary 0 c
    let k := fun _ : Unit => joinThen 0 1 c
    ∃ h, M.AgreeAlong c d h ∧ ¬ M.AgreeAlong (c.bind k) (d.bind k) h ∧
      ∀ s : Finset ℕ, ∃ D f e, s ⊆ D ∧ (line f e).Fits h (0 : ℕ) ∧
        M.AInfs (line f e) D (c.bind k) h (0 : ℕ) ∧
        ¬ M.AInfs (line f e) D (d.bind k) h (0 : ℕ) := by
  intro M c d k
  obtain ⟨h, key, _, test⟩ := enumeration_witness
  refine ⟨h, temporary_agree key (supp_subset fun _ _ => rfl), ?_, ?_⟩
  · intro agree
    obtain ⟨D, E, q, _, fit, inf, no⟩ := test ∅
    simp only [c, d, k, temporary, joinThen, Tree.bind_node, Tree.ret_bind] at agree
    exact no ((agree.infs E D q fit).mp inf)
  · intro s
    obtain ⟨D, E, q, sub, fit, inf, no⟩ := test s
    obtain ⟨p, start, steps⟩ := infs_branch_iff.mp inf
    refine ⟨D, E.frame ∘ p.state, p.event, sub, ?_, ?_⟩
    · change E.Fits h (p.state 0)
      rwa [start]
    simp only [c, d, k, temporary, joinThen, Tree.bind_node, Tree.ret_bind]
    exact ⟨steps, fun bad => no (infs_branch_iff.mpr ⟨p, start, bad⟩)⟩

theorem dagger_failure :
    let M := raW ℕ Unit
    let c := Tree.dagger (releaseBody false) false
    let d := Tree.dagger (releaseBody true) false
    ∃ (h : WStore ℕ Unit) (s : Finset ℕ),
      (∀ a, FunSupports (↑s : Set ℕ) (releaseBody a)) ∧
      (∀ a i, ¬ M.Faults (releaseBody a i) h) ∧
      (∀ a i B z k, M.Exits (releaseBody a i) h B (.inr z) k → k = h) ∧
      (∀ i, M.AgreeAlong (releaseBody false i) (releaseBody true i) h) ∧
      M.AgreeNom (s ∪ supp false ∪ supp h) c d h ∧ ¬ M.AgreeAlong c d h := by
  intro M c d
  obtain ⟨h, s, hs, safe, back, _, fail⟩ := unrestricted_loop_counterexample
  have enabled : M.step ⟨RKind.join, (0, 1)⟩ h ≠ none := fun bad =>
    safe false true ⟨_, _, _, _, .refl .., rfl, bad⟩
  obtain ⟨_, U, _, key, _⟩ := join_ne_none_iff.mp (sub_step_ne_none.mp enabled)
  have body (i : Bool) : M.AgreeAlong (releaseBody false i) (releaseBody true i) h := by
    cases i
    · exact temporary_agree key (supp_subset fun _ _ => rfl)
    · exact AgreeAlong.refl _ _
  refine ⟨h, s, hs, safe, back, body, ?_, fun e => fail (agreeAlong_iff.mp e).1⟩
  have lift (a b : Bool) (inc : ∀ i, M.RefAlong (releaseBody a i) (releaseBody b i) h) :
      M.RefNom (s ∪ supp false ∪ supp h)
        (Tree.dagger (releaseBody a) false) (Tree.dagger (releaseBody b) false) h := by
    apply nominal_dagger (hs a) (hs b) (fun _ k => k = h) _ _ _ rfl
    · rintro i _ rfl
      exact safe a i
    · rintro i _ B z k rfl e
      exact back a i B z k e
    · rintro i _ rfl
      exact along_nominal (inc i)
  exact agreeNom_iff.mpr ⟨lift false true fun i => (agreeAlong_iff.mp (body i)).1,
    lift true false fun i => (agreeAlong_iff.mp (body i)).2⟩

end SSA.SeparationComparison.Unrestricted.Proofs
