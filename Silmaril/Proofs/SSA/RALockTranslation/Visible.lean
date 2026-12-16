module

public import Silmaril.SSA.RALockTranslation.Visible.Defs

/-! Per-location currency in Neel Krishnaswami's well-formed RA machine,
parallel §§9.4(a,d,e). See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine SeparationComparison.History

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {w z : WStore A V} {l ρ x n : A} {U T : View A} {H : Hist A V} {v b : V} {B : Finset A}

omit [Infinite A] in
/-- A cell owned by an SC part is visible in the whole, including in any frame. -/
theorem visible_in_frame {p f : WStore A V} {σ : A → Option V} (hp : p ∈ scA l σ)
    (hx : σ x = some v) (hj : Join p f w) : ∃ H, Visible w l x H v := by
  obtain ⟨U, hu, hl, hc⟩ := hp
  have hn : x ≠ l := fun e => by rw [e, hl] at hx; cases hx
  rcases hc x hn with ⟨he, _⟩ | ⟨u, H, M, he, hH, ht, hm⟩
  · rw [he] at hx
    cases hx
  cases he.symm.trans hx
  have hj' : Join p.val f.val w.val := hj
  exact ⟨H, U, M, Store.join_val hj' hu, Store.join_val hj' hH, ht, hm⟩

omit [Infinite A] in
/-- Arbitrary intervening activity is harmless if these two cells survive unchanged. -/
theorem visible_of_eq (hv : Visible w l x H v)
    (hl : z.val.val l = w.val.val l) (hx : z.val.val x = w.val.val x) : Visible z l x H v := by
  obtain ⟨U, M, hu, hh, ht, hm⟩ := hv
  exact ⟨U, M, hl.trans hu, hx.trans hh, ht, hm⟩

/-- An enabled well-formed RA operation has an actual supported tree step. -/
theorem operation_exists (a : (raSig A V).Act) (he : (raW A V).step a w ≠ none) :
    ∃ B b z, (raW A V).Step (Tree.op a) w B (Tree.ret b) z := by
  obtain ⟨O, ho⟩ := Option.ne_none_iff_exists'.mp he
  have hne : O.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e =>
    raW_not_blocked a w (ho.trans (congrArg some e))
  obtain ⟨D, c', t, h⟩ := exists_step (Tree.supports_op (supp_supports a)) ho hne
  obtain ⟨_, a', _, _, _, _, _, rfl⟩ := h.node_inv
  exact ⟨D, a', t, h⟩

/-- Release copies the view and binds a key fresh for the entire store. -/
theorem fork_copy (hu : w.val.val l = some (.view U))
    (st : (raW A V).Step (Tree.op ⟨RKind.fork, l⟩) w B (Tree.ret n) z) :
    B = {n} ∧ n ∉ supp (𝔸 := A) w.val ∧ z.val = w.val.put n (some (.view U)) := by
  obtain ⟨O, a, ho, hm, hb, _, hw, eq⟩ := (Step.of_sub st).node_inv
  obtain rfl := Tree.ret_inj eq
  rw [step_fork] at ho
  obtain ⟨c, d, hc, hd, he, hn, _, hz⟩ := newStep_mem
    (fun _ _ _ hf hc _ => forkF_fix hf hc) ho hm hb hw (Finset.disjoint_empty_right _)
  cases hc.symm.trans hu
  cases hd
  exact ⟨he, hn, hz⟩

/-- Acquire takes the pointwise maximum and consumes the reader's old view key. -/
theorem join_views (hu : w.val.val l = some (.view U)) (ht : w.val.val ρ = some (.view T))
    (st : (raW A V).Step (Tree.op ⟨RKind.join, (l, ρ)⟩) w B (Tree.ret ()) z) :
    B = ∅ ∧ l ≠ ρ ∧ z.val = (w.val.put ρ none).put l (some (.view (U ⊔ T))) := by
  obtain ⟨O, a, ho, hm, hb, _⟩ := (Step.of_sub st).node_inv
  rw [step_join] at ho
  obtain ⟨he, hn, _, _, _, _, hv, hw, ⟨_, _, rfl, rfl, rfl, rfl⟩, hz⟩ := relStep_mem ho hm hb
  cases hv.symm.trans hu
  cases hw.symm.trans ht
  exact ⟨he, hn, hz⟩

/-- No currency hypothesis on the arriving reader. Well-formedness prevents overshoot. -/
theorem join_visible (hv : Visible w l x H v) (ht : w.val.val ρ = some (.view T))
    (st : (raW A V).Step (Tree.op ⟨RKind.join, (l, ρ)⟩) w B (Tree.ret ()) z) :
    Visible z l x H v := by
  obtain ⟨U, M, hu, hh, hl, hm⟩ := hv
  obtain ⟨_, _, hz⟩ := join_views hu ht st
  have hxl : x ≠ l := fun e => by rw [e, hu] at hh; cases hh
  have hxr : x ≠ ρ := fun e => by rw [e, ht] at hh; cases hh
  have he : (U ⊔ T).ts x = U.ts x := by
    rw [View.sup_ts, max_eq_left (hl.2 _ (w.property _ _ _ ht rfl x H hh))]
  refine ⟨U ⊔ T, M, ?_, ?_, he.symm ▸ hl, he.symm ▸ hm⟩
  · rw [hz, Store.put_val_self]
  · rw [hz, Store.put_val_ne _ _ hxl, Store.put_val_ne _ _ hxr, hh]

/-- The reader gets the last value and remains current at this history. -/
theorem latest_read (hv : Visible w l x H v)
    (st : (raW A V).Step (Tree.op ⟨RKind.read, (l, x)⟩) w B (Tree.ret b) z) :
    B = ∅ ∧ b = v ∧ Visible z l x H v := by
  obtain ⟨U, M, hu, hh, hl, hm⟩ := hv
  obtain ⟨O, a, ho, ha, hb, _, _, eq⟩ := (Step.of_sub st).node_inv
  obtain rfl := Tree.ret_inj eq
  rw [RA.step_read] at ho
  obtain ⟨he, hn, _, _, _, _, hu', hh', ⟨_, _, t, _, rfl, rfl, hle, hm', rfl, rfl⟩, hz⟩ :=
    relStep_mem ho ha hb
  cases hu'.symm.trans hu
  cases hh'.symm.trans hh
  have hit := hl.2 t (by rw [hm']; exact Option.some_ne_none _)
  obtain rfl := le_antisymm hit hle
  cases hm'.symm.trans hm
  have et : (U ⊔ M).ts x = U.ts x := by
    rw [View.sup_ts, max_eq_left (hl.2 _ (w.property _ _ _ hh ⟨_, _, hm⟩ x H hh))]
  refine ⟨he, rfl, U ⊔ M, M, ?_, ?_, et.symm ▸ hl, et.symm ▸ hm⟩
  · rw [hz, Store.put_val_self]
  · rw [hz, Store.put_val_ne _ _ hn.symm, Store.put_val_self]

/-- A current writer appends strictly beyond the entire history.
All old payloads and published views survive. -/
theorem publish (hv : Visible w l x H v) (hu : w.val.val l = some (.view U))
    (st : (raW A V).Step (Tree.op ⟨RKind.write, (l, x, b)⟩) w B (Tree.ret ()) z) :
    B = ∅ ∧ ∃ t, U.ts x < t ∧ (∀ j, H.msg j ≠ none → j < t) ∧
      z.val = (w.val.put x (some (.hist (H.add t (b, U.set x t))))).put l (some (.view (U.set x t))) ∧
      Visible z l x (H.add t (b, U.set x t)) b := by
  obtain ⟨_, M, hu', hh, hl, _⟩ := hv
  cases hu'.symm.trans hu
  obtain ⟨O, _, ho, hm, hb, _⟩ := (Step.of_sub st).node_inv
  rw [RA.step_write] at ho
  obtain ⟨he, hn, _, _, _, _, hu', hh', ⟨_, _, t, rfl, rfl, ht, _, rfl, rfl⟩, hz⟩ :=
    relStep_mem ho hm hb
  cases hu'.symm.trans hu
  cases hh'.symm.trans hh
  refine ⟨he, t, ht, fun j hj => lt_of_le_of_lt (hl.2 j hj) ht, hz, U.set x t, U.set x t, ?_, ?_, ?_, ?_⟩
  · rw [hz, Store.put_val_self]
  · rw [hz, Store.put_val_ne _ _ hn.symm, Store.put_val_self]
  · rw [View.set_ts_self]
    refine ⟨by rw [Hist.add_msg_self]; exact Option.some_ne_none _, fun j hj => ?_⟩
    by_cases h : j = t
    · exact le_of_eq h
    rw [Hist.add_msg_ne _ _ h] at hj
    exact (hl.2 j hj).trans ht.le
  · rw [View.set_ts_self, Hist.add_msg_self]

end SSA.RALockTranslation.Proofs
