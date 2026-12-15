module

public import Silmaril.Semantics.BrookesRA.Access.Defs

public section
noncomputable section

namespace Silmaril.Semantics.BrookesRA.Proofs

open Classical
variable {L V : Type} {M : Model} {a : View L} {μ : Memory L V} {n e : Message L V}

theorem down_insert (h : down a μ) : down a (insert n μ) := by
  intro l
  obtain ⟨k, hk, rest⟩ := h l
  exact ⟨k, Finset.mem_insert_of_mem hk, rest⟩

theorem release_fresh (r : Release a μ n) : n ∉ μ := by
  intro hn
  rcases r.free n hn with h | h | h
  · exact h rfl
  · exact (not_le_of_gt r.valid) h
  · exact (not_le_of_gt r.valid) h

theorem release_grows (r : Release a μ n) : a ≤ n.view := by
  intro l
  by_cases h : l = n.loc
  · subst l
    exact r.later.le
  · rw [r.carries, Function.update_of_ne h]

theorem release_down (ha : down a μ) (r : Release a μ n) : down n.view (insert n μ) := by
  intro l
  by_cases h : l = n.loc
  · exact ⟨n, Finset.mem_insert_self .., h.symm, rfl, le_rfl⟩
  · obtain ⟨k, hk, hl, hp, hv⟩ := ha l
    refine ⟨k, Finset.mem_insert_of_mem hk, hl, ?_, hv.trans (release_grows r)⟩
    unfold points at hp ⊢
    rw [r.carries, hl, Function.update_of_ne h]
    simpa [hl] using hp

/-- Old messages cannot point to the new timestamp. In particular no cycle
can use a newly added vertex. -/
theorem release_no_incoming (w : WellFormed μ) (r : Release a μ n) :
    ¬ edge (insert n μ) e n := by
  rintro ⟨he, _, ne, hp⟩
  have old := (Finset.mem_insert.mp he).resolve_left ne
  obtain ⟨k, hk, hl, ht, _⟩ := w.causal e old n.loc
  have eq : n.time = k.time := hp.symm.trans (hl ▸ ht)
  rcases r.free k hk with diff | before | after
  · exact diff hl.symm
  · exact (not_le_of_gt (w.valid k hk)) (eq ▸ before)
  · exact (not_le_of_gt r.valid) (eq.symm ▸ after)

theorem release_wellFormed (w : WellFormed μ) (ha : down a μ) (r : Release a μ n) :
    WellFormed (insert n μ) := by
  have old {x y} (s : edge (insert n μ) x y) : y ∈ μ := by
    rcases Finset.mem_insert.mp s.2.1 with eq | hy
    · subst y
      exact (release_no_incoming w r s).elim
    · exact hy
  have path {x y} (p : Relation.TransGen (edge (insert n μ)) x y) :
      y ∈ μ ∧ (x ∈ μ → Relation.TransGen (edge μ) x y) := by
    induction p with
    | single s => exact ⟨old s, fun hx => .single ⟨hx, old s, s.2.2⟩⟩
    | tail _ s ih => exact ⟨old s, fun hx => (ih.2 hx).tail ⟨ih.1, old s, s.2.2⟩⟩
  refine ⟨⟨n, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with eq | hx
    · exact eq.symm ▸ r.valid
    · exact w.valid x hx
  · intro x hx y hy ne
    rcases Finset.mem_insert.mp hx with hx | hx <;>
      rcases Finset.mem_insert.mp hy with hy | hy
    · exact (ne (hx.trans hy.symm)).elim
    · exact hx.symm ▸ r.free y hy
    · subst y
      rcases r.free x hx with h | h | h
      · exact .inl h.symm
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · exact w.scattered x hx y hy ne
  · intro x hx
    rcases Finset.mem_insert.mp hx with eq | hx
    · subst x
      exact release_down ha r
    · exact down_insert (w.causal x hx)
  · intro x cycle y hy hl
    have min := w.cycles x ((path cycle).2 (path cycle).1)
    rcases Finset.mem_insert.mp hy with eq | hy
    · subst y
      obtain ⟨k, hk, loc, pt, _⟩ := ha n.loc
      have lt : k.time < n.time := by rw [← pt, loc]; exact r.later
      exact (min k hk (loc.trans hl)).trans lt.le
    · exact min y hy hl

theorem publish_valid (w : WellFormed μ) (ha : down a μ) (r : Release a μ n) :
    Valid (publish a μ n) := by
  refine ⟨by simp [publish], ?_, by simp [publish], ha, release_down ha r,
    release_grows r, ?_⟩
  · simp [publish, w, release_wellFormed w ha r]
  · intro e he
    have mem : e ∈ insert n μ ∧ e ∉ μ := by simpa [own, publish] using he
    have eq := (Finset.mem_insert.mp mem.1).resolve_right mem.2
    subst e
    exact ⟨release_grows r, le_rfl, r.later⟩

theorem store_hits (w : WellFormed μ) (ha : down a μ) (r : Release a μ n) :
    Hits (store (M := M) n.loc n.val) a μ n.view (insert n μ) () := by
  exact Close.seed (publish_valid w ha r)
    ⟨a, μ, n, ⟨release_fresh r, rfl, rfl, r.carries⟩, rfl⟩

theorem rewind_hits {X : Type} {P : Behavior L V M X} {x : X} {b c : View L}
    {ρ : Memory L V} (m : M.hasConcrete) (ha : down a μ) (le : a ≤ b)
    (h : Hits P b μ c ρ x) : Hits P a μ c ρ x := by
  have v := P.valid h
  apply P.stable h (concrete_rule m (.rewind le))
  refine ⟨v.nonempty, v.steps, v.gaps, ha, v.final, le.trans v.grows, ?_⟩
  intro k hk
  obtain ⟨lo, hi, lt⟩ := v.bounds k hk
  exact ⟨le.trans lo, hi, lt_of_le_of_lt (le _) lt⟩

/-- Fig. 9, updating RMW. Acquire first, then release into the interval
starting at the acquired timestamp. -/
theorem rmw_hits [Countable V] (m : M.hasConcrete) (w : WellFormed μ)
    (ha : down a μ) (hn : n ∈ μ) (visible : a n.loc ≤ n.time)
    (φ : V → Option V) (update : φ n.val = some e.val)
    (loc : e.loc = n.loc) (start : e.start = n.time) (r : Release (join a n.view) μ e) :
    Hits (rmw (M := M) n.loc φ) a μ e.view (insert e μ) n.val := by
  let b := join a n.view
  have hb := join_down ha (w.causal n hn)
  have le : a ≤ b := fun _ => le_max_left _ _
  apply rewind_hits m ha le
  refine Close.seed (publish_valid w hb r) ⟨b, μ, n, hn, rfl, max_eq_right visible, rfl, ?_⟩
  rw [update]
  exact ⟨e, ⟨release_fresh r, loc, rfl, loc ▸ r.carries⟩, start, rfl⟩

theorem readonly_hits [Countable V] (m : M.hasConcrete) (w : WellFormed μ)
    (ha : down a μ) (hn : n ∈ μ) (visible : a n.loc ≤ n.time)
    (φ : V → Option V) (ro : φ n.val = none) :
    Hits (rmw (M := M) n.loc φ) a μ (join a n.view) μ n.val := by
  have h := acquire w ha hn visible φ ro
  rcases m with rfl | rfl
  · exact h
  · exact concrete_into_abstract h

end Silmaril.Semantics.BrookesRA.Proofs
