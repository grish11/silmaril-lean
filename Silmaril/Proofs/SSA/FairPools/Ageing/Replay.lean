module

public import Silmaril.SSA.FairPools.Ageing.Defs

/-! Count the eligible losses before the next selection. Strong
fairness bounds this count for each id, even if it is never selected. -/

public section
namespace SSA.FairPools.Proofs
variable {ι : Type*} [DecidableEq ι] {P E : ℕ → Finset ι} {pick : ℕ → ι}

private def losses (E : ℕ → Finset ι) (pick : ℕ → ι) (n : ℕ) (i : ι) : Set ℕ :=
  {k | n ≤ k ∧ i ∈ E k ∧ ∀ j, n ≤ j → j ≤ k → pick j ≠ i}

omit [DecidableEq ι] in
private theorem bounded_losses (hf : Strong (fun k i => i ∈ E k) pick) (n : ℕ) (i : ι) :
    (losses E pick n i).Finite := by
  have bound : ¬ Often (fun k => k ∈ losses E pick n i) := by
    intro h
    have often : Often (fun k => i ∈ E k) := by
      intro j
      obtain ⟨k,hk,_,he,_⟩ := h j
      exact ⟨k,hk,he⟩
    obtain ⟨j,hj,he⟩ := hf i often n
    obtain ⟨_,hk,_,_,hn⟩ := h j
    exact hn j hj hk he
  unfold Often at bound
  push Not at bound
  obtain ⟨j,hj⟩ := bound
  exact (Finset.range j).finite_toSet.subset fun k hk =>
    Finset.mem_range.mpr (lt_of_not_ge fun h => hj k h hk)

private theorem counters (hf : Strong (fun k i => i ∈ E k) pick) :
    ∃ z : ℕ → ι → ℤ, (∀ n i, 0 ≤ z n i) ∧ (∀ n, z n (pick n) = 0) ∧
      ∀ n i, i ≠ pick n → z (n+1) i = if i ∈ E n then z n i - 1 else z n i := by
  let f n i := (bounded_losses hf n i).toFinset
  have mem (n i k) : k ∈ f n i ↔ n ≤ k ∧ i ∈ E k ∧ ∀ j, n ≤ j → j ≤ k → pick j ≠ i :=
    Set.Finite.mem_toFinset _
  refine ⟨fun n i => (f n i).card, fun _ _ => Int.natCast_nonneg _, ?_, ?_⟩
  · intro n
    have hem : f n (pick n) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k h => by
      obtain ⟨hk,_,hn⟩ := (mem n _ k).mp h
      exact hn _ le_rfl hk rfl
    simp [hem]
  · intro n i hn
    have eq : f (n+1) i = (f n i).erase n := by
      ext k
      rw [Finset.mem_erase,mem,mem]
      constructor
      · rintro ⟨hk,he,hr⟩
        refine ⟨by omega,by omega,he,fun j hj hj' => ?_⟩
        rcases hj.eq_or_lt with rfl | hj
        · exact Ne.symm hn
        · exact hr j hj hj'
      · rintro ⟨ne,hk,he,hr⟩
        exact ⟨by omega,he,fun j hj => hr j (by omega)⟩
    dsimp only
    rw [eq]
    split
    · rename_i he
      have hx : n ∈ f n i := (mem n i n).mpr ⟨le_rfl,he,fun j h h' => by
        obtain rfl := le_antisymm h' h
        exact Ne.symm hn⟩
      have := Finset.card_erase_add_one hx
      omega
    · rename_i he
      rw [Finset.erase_eq_of_notMem fun h => he ((mem _ _ _).mp h).2.1]

theorem strong_replay (hp : ∀ k, E k ⊆ P k) (ha : ∀ k, pick k ∈ E k)
    (hf : Strong (fun k i => i ∈ E k) pick) : ∃ z, Ageing P E pick z := by
  obtain ⟨z,hn,hp₀,hu⟩ := counters hf
  refine ⟨z,fun i _ => hn 0 i, fun k => ⟨hp k, ha k, fun i _ => (hp₀ k).le.trans (hn k i),?_⟩⟩
  intro i _
  split
  · exact hn _ _
  · rename_i h
    exact hu _ _ (not_or.mp h).2

theorem prefix_iff {t : ℕ} :
    AgePrefix P E pick t ↔ ∀ k, k < t → E k ⊆ P k ∧ pick k ∈ E k := by
  constructor
  · rintro ⟨_,_,h⟩ k hk
    exact ⟨(h k hk).1,(h k hk).2.1⟩
  intro legal
  let F k := if k < t then E k else ∅
  have hf : Strong (fun k i => i ∈ F k) pick := by
    intro i h
    obtain ⟨k,hk,he⟩ := h t
    simp [F,not_lt_of_ge hk] at he
  obtain ⟨z,hn,hp,hu⟩ := counters hf
  refine ⟨z,fun i _ => hn 0 i,fun k hk => ⟨(legal k hk).1,(legal k hk).2,?_,?_⟩⟩
  · exact fun i _ => (hp k).le.trans (hn k i)
  · intro i _
    split
    · exact hn _ _
    · rename_i h
      simpa only [F,ite_eq_left hk] using hu k i (not_or.mp h).2

end SSA.FairPools.Proofs
