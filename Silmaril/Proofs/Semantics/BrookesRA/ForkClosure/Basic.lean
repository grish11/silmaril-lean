module

public import Silmaril.Semantics.BrookesRA.ForkClosure.Defs

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.ForkClosure.Proofs

open Classical
variable {L V X Y : Type}

private theorem initial : Initial (xy 0 0) initialMem := by
  refine ⟨⟨x0, by simp [initialMem]⟩, ?_, ?_, ?_⟩
  · simp [initialMem, Message.valid, Message.time, x0, y0, xy]; decide +kernel
  · simp [initialMem, x0, y0]
  · intro l
    cases l
    · refine ⟨x0, ⟨by simp [initialMem], rfl⟩, ?_⟩
      simp [initialMem, x0, y0]
    · refine ⟨y0, ⟨by simp [initialMem], rfl⟩, ?_⟩
      simp [initialMem, x0, y0]

private theorem release_x2 : Release (xy 0 0) initialMem x2 := by
  refine ⟨by unfold Message.valid; decide +kernel, by decide +kernel, ?_, ?_⟩
  · funext l
    cases l <;> simp [Message.time, x2, xy]
  · simp [initialMem, Message.apart, x0, y0, x2, Message.time, xy]

private theorem release_y1 : Release (xy 0 0) (insert x2 initialMem) y1 := by
  refine ⟨by unfold Message.valid; decide +kernel, by decide +kernel, ?_, ?_⟩
  · funext l
    cases l <;> simp [Message.time, y1, xy]
  · simp [initialMem, Message.apart, x0, y0, x2, y1, Message.time, xy]

private theorem release_strong : Release (xy 0 1) base x1 := by
  refine ⟨by unfold Message.valid; decide +kernel, by decide +kernel, ?_, ?_⟩
  · funext l
    cases l <;> simp [Message.time, x1, xy]
  · simp [base, initialMem, Message.apart, x0, y0, x2, y1, x1, Message.time, xy]

private theorem release_weak : Release (xy 0 0) base x1Weak := by
  refine ⟨by unfold Message.valid; decide +kernel, by decide +kernel, ?_, ?_⟩
  · funext l
    cases l <;> simp [Message.time, x1Weak, x1, xy]
  · simp [base, initialMem, Message.apart, x0, y0, x2, y1, x1Weak, x1, Message.time, xy]

private theorem base_wf : WellFormed base :=
  release_wellFormed (release_wellFormed (initial_wellFormed initial) (initial_down initial) release_x2)
    (down_insert (initial_down initial)) release_y1

private theorem zero_down : down (xy 0 0) base :=
  down_insert (down_insert (initial_down initial))

private theorem y1_down : down (xy 0 1) base :=
  release_down (down_insert (initial_down initial)) release_y1

private theorem x2_down : down (xy 2 0) base :=
  down_insert (release_down (initial_down initial) release_x2)

private theorem strong_down : down (xy 1 1) strongMem :=
  release_down y1_down release_strong

private theorem weak_down : down (xy 1 0) weakMem :=
  release_down zero_down release_weak

-- At x@1 a downward lower bound would require y ≥ 1, but the second child has y = 0.
private theorem lower : infAt strongMem (xy 1 1) (xy 2 0) (xy 0 0) := by
  refine ⟨down_insert zero_down, ?_, ?_, ?_⟩
  · intro l; cases l <;> decide +kernel
  · intro l; cases l <;> decide +kernel
  intro v hv va vb l
  cases l
  · obtain ⟨n, hn, hx, ht, hle⟩ := hv false
    simp only [strongMem, base, initialMem, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact ((by decide +kernel : ¬ x1.view true ≤ xy 2 0 true) ((hle true).trans (vb true))).elim
    · cases hx
    · exact ((by decide +kernel : ¬ x2.view false ≤ xy 1 1 false) ((hle false).trans (va false))).elim
    · exact ht.le
    · cases hx
  · exact vb true

theorem infima :
    infAt strongMem (xy 1 1) (xy 2 0) (xy 0 0) ∧ infAt weakMem (xy 1 1) (xy 2 0) (xy 1 0) := by
  refine ⟨lower, weak_down, ?_, ?_, ?_⟩
  · intro l; cases l <;> decide +kernel
  · intro l; cases l <;> decide +kernel
  · intro v _ va vb l
    cases l
    · exact va false
    · exact vb true

private theorem exit_eq : join (xy 1 1) (xy 2 0) = xy 2 1 := by
  funext l; cases l <;> decide +kernel

theorem memories :
    WellFormed strongMem ∧ down (xy 1 1) strongMem ∧ down (xy 2 0) strongMem ∧
    WellFormed weakMem ∧ down (xy 1 1) weakMem ∧ down (xy 2 0) weakMem := by
  have eq : join (xy 1 0) (xy 0 1) = xy 1 1 := by funext l; cases l <;> decide +kernel
  exact ⟨release_wellFormed base_wf y1_down release_strong, strong_down, down_insert x2_down,
    release_wellFormed base_wf zero_down release_weak,
    eq ▸ join_down weak_down (down_insert y1_down), down_insert x2_down⟩

private theorem pair_valid {μ : Memory Bool UInt8} (h : WellFormed μ)
    (hz : down (xy 0 0) μ) (hl : down (xy 2 1) μ) :
    Valid (forkFrame μ) := by
  refine ⟨by simp [forkFrame], by simp [forkFrame, h], by simp [forkFrame], hz, hl, ?_, ?_⟩
  · change xy 0 0 ≤ xy 2 1
    intro l; cases l <;> decide +kernel
  · simp [own, forkFrame]

theorem frames : Valid (forkFrame strongMem) ∧ Valid (forkFrame weakMem) := by
  obtain ⟨w, ha, hb, w', ha', hb'⟩ := memories
  exact ⟨pair_valid w (down_insert zero_down) (exit_eq ▸ join_down ha hb),
    pair_valid w' (down_insert zero_down) (exit_eq ▸ join_down ha' hb')⟩

theorem loosens : Generating (forkFrame strongMem) (forkFrame weakMem) := by
  have h : Message.weaker x1Weak x1 := by
    refine ⟨release_weak.valid, release_strong.valid, rfl, rfl, rfl, rfl, ?_⟩
    intro l; cases l <;> decide +kernel
  have fresh' : fresh [(base, base), (base, base)] {x1Weak, x1} := by
    simp [fresh, release_fresh release_weak, release_fresh release_strong]
  simpa [forkFrame, strongMem, weakMem, outside, addSuffix, mapMem] using
    (Generating.loosen (a := xy 0 0) (b := xy 2 1) (u := []) h fresh')

private theorem entry_grows {s t : Frame L V} (h : Generating s t) : s.first ≤ t.first := by
  cases h with
  | loosen _ _ => exact le_rfl
  | expel _ _ => exact le_rfl
  | @condense a' _ _ _ _ e hd _ _ =>
    change a' ≤ pull e a'
    unfold pull
    split
    · rename_i h
      intro l
      by_cases hl : l = e.loc
      · subst l
        simp only [Function.update_self, h]
        exact hd.2.1.le
      · simp [hl]
    · exact le_rfl

theorem alphabets_finite : Finite Bool ∧ Finite UInt8 :=
  ⟨inferInstance, Finite.of_injective UInt8.toFin (fun _ _ h => UInt8.toFin_inj.mp h)⟩

theorem input_properties (P : Behavior Bool UInt8 .generating X) :
    traces (asNull P).accepts = traces P.accepts ∧ (traces P.accepts).Countable ∧
    (∀ t r, P.accepts t r → Valid t) ∧ saturate .generating P.accepts = P.accepts := by
  have := alphabets_finite.2
  refine ⟨rfl, countable_iff.mpr P.small, fun _ _ h => P.valid h, ?_⟩
  funext t r
  apply propext
  exact ⟨close_least (fun _ _ h => h) (fun _ _ h g v => P.stable h g v),
    fun h => .seed (P.valid h) h⟩

private theorem entry_bound {x r : X} {t : Frame Bool UInt8} (h : (operand x).accepts t r) :
    xy 1 0 ≤ t.first := by
  apply close_least (Q := fun u => xy 1 0 ≤ u.first) _ _ h
  · obtain ⟨_, left, right, _⟩ := infima.2
    rintro _ _ ⟨_, rfl | rfl⟩
    · exact left
    · exact right
  · exact fun _ _ le g _ => le.trans (entry_grows g)

theorem null_subset (P : Behavior L V .generating X) (Q : Behavior L V .generating Y) :
    traces (parallel (asNull P) (asNull Q)).accepts ⊆ traces (parallel P Q).accepts := by
  rintro ⟨t, r⟩ h
  obtain ⟨v, seed⟩ := close_null.mp h
  exact .seed v seed

theorem saturate_null_parallel (P : Behavior L V .generating X) (Q : Behavior L V .generating Y) :
    saturate .generating (parallel (asNull P) (asNull Q)).accepts = (parallel P Q).accepts := by
  funext t z
  apply propext
  -- Forgetting input stability leaves the shuffle seeds unchanged.
  let S := fun u => parallelSeed P Q u z
  change Close .generating (Close .null S) t ↔ Close .generating S t
  constructor
  · exact close_mono (fun _ _ step => step) (fun _ hs => (close_null.mp hs).2)
  · exact close_least (fun _ v hs => .seed v (.seed v hs)) (fun _ _ hs step v => .step hs step v)

theorem separation (x : X) (y : Y) :
    (parallel (asNull (operand x)) (asNull (operand y))).accepts (forkFrame strongMem) (x, y) ∧
    (parallel (operand x) (operand y)).accepts (forkFrame weakMem) (x, y) ∧
    ¬ (parallel (asNull (operand x)) (asNull (operand y))).accepts (forkFrame weakMem) (x, y) := by
  have l : (operand x).accepts (idle (xy 1 1) strongMem) x :=
    .seed (idle_valid memories.1 strong_down) ⟨rfl, .inl rfl⟩
  have r : (operand y).accepts (idle (xy 2 0) strongMem) y :=
    .seed (idle_valid memories.1 (down_insert x2_down)) ⟨rfl, .inr rfl⟩
  have seed : parallelSeed (operand x) (operand y) (forkFrame strongMem) (x, y) :=
    ⟨_, _, l, r, .left _ (.right _ .nil), lower, exit_eq.symm⟩
  refine ⟨.seed frames.1 seed, .step (.seed frames.1 seed) loosens frames.2, ?_⟩
  -- In weakMem, (1,0) is downward and lies below every possible pair of entries.
  intro h
  obtain ⟨_, _, _, hs, ht, _, inf, _⟩ := close_null.mp h
  have le : xy 1 0 ≤ xy 0 0 := inf.2.2.2 _ weak_down (entry_bound hs) (entry_bound ht)
  exact (by decide +kernel : ¬ xy 1 0 false ≤ xy 0 0 false) (le false)

theorem strict_subset (x : X) (y : Y) :
    traces (parallel (asNull (operand x)) (asNull (operand y))).accepts ⊂
      traces (parallel (operand x) (operand y)).accepts := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨null_subset _ _, ?_⟩
  intro eq
  have h : (forkFrame weakMem, (x, y)) ∈ traces (parallel (operand x) (operand y)).accepts :=
    (separation x y).2.1
  rw [← eq] at h
  exact (separation x y).2.2 h

end Silmaril.Semantics.BrookesRA.ForkClosure.Proofs
