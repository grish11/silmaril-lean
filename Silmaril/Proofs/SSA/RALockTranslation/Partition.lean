module

public import Silmaril.SSA.RALockTranslation.Handoff.Thms

/-! Ownership at both sides of a lock handoff, with a fixed external frame.
Uses Neel Krishnaswami's RA locality, SC.split and SC.sync. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]
  {l n ρ : A} {σ κ : A → Option V} {w w' p q f u : WStore A V} {B : Finset A}

private theorem on_part {a : (raSig A V).Act} {b : (raSig A V).Ret a.kind}
    (he : (raW A V).step a p ≠ none) (hj : Join p f w)
    (hs : (raW A V).Step (Tree.op a) w B (Tree.ret b) w') :
    ∃ p', Join p' f w' ∧ (raW A V).Step (Tree.op a) p B (Tree.ret b) p' := by
  obtain ⟨O, r, ho, hm, hb, ha, hw, _⟩ := step_op_iff.mp hs
  have hl := (raW_localAct a).persAct
  obtain ⟨z, hz⟩ := hl.frame he hj ho hm hb ha hw
  exact ⟨z, hz, hl.step_move WStore.w1 he hj hs hz (join_emp _) (join_emp _)
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)⟩

/-- A real release fork partitions the owned histories while retaining
the identical frame and the actual fresh name. -/
theorem fork_owned (hp : p ∈ scA l (hunion σ κ)) (sep : ∀ y, σ y = none ∨ κ y = none)
    (hj : Join p f w) (hs : (raW A V).Step (Tree.op ⟨RKind.fork, l⟩) w B (Tree.ret n) w') :
    ∃ z ∈ star (scA n σ) (scA l κ), Join z f w' := by
  obtain ⟨U, hu, _⟩ := id hp
  obtain ⟨z, hz, step⟩ := on_part (sub_step_ne_none.mpr (fork_ne_none_iff.mpr ⟨U, hu⟩)) hj hs
  obtain ⟨_, fresh, eq⟩ := fork_copy hu step
  obtain ⟨r, k, h, hr, hk⟩ := SC.split sep hp hu (Store.val_eq_none fresh)
  rw [← eq] at h
  have h' : Join r k z.val := h
  exact ⟨z, ⟨⟨r, WF.down z.2 h'⟩, ⟨k, WF.down z.2 (join_comm h')⟩, hr, hk, h'⟩, hz⟩

/-- Joining two exact owners makes the union current, on the part alone.
No requirement that either input view is current for its peer's cells. -/
theorem join_owned (hp : p ∈ scA ρ σ) (hq : q ∈ scA l κ) (hj : Join p q u) (hf : Join u f w)
    (hs : (raW A V).Step (Tree.op ⟨RKind.join, (l, ρ)⟩) w B (Tree.ret ()) w') :
    ∃ z ∈ scA l (hunion σ κ), Join z f w' := by
  obtain ⟨T, ht, _⟩ := id hp
  obtain ⟨U, hu, _⟩ := id hq
  have j : Join p.val q.val u.val := hj
  have hn : l ≠ ρ := fun e => by
    have hd := (Store.join_iff.mp j).1 ρ
    rw [e] at hu
    simp [ht, hu] at hd
  obtain ⟨z, hz, step⟩ := on_part (sub_step_ne_none.mpr (join_ne_none_iff.mpr
    ⟨hn, U, T, Store.join_val (join_comm j) hu, Store.join_val j ht⟩)) hf hs
  obtain ⟨O, b, ho, hm, hb, _⟩ := (Step.of_sub step).node_inv
  rw [step_join] at ho
  exact ⟨z, SC.sync u.property j hp hq (relStep_mem ho hm hb).2, hz⟩

/-- Framed transfer of a resource satisfying the registered invariant.
The outgoing thread keeps its heap at n. The incoming thread owns its
private heap plus that very guarded heap, both current at the lock key. -/
theorem handoff_owned {Srt L : Type} {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
    {g : Registry A L El} {i : L} {F : Finset L} {σ η κ : Heap A}
    {p q f u w : WStore A (Val A)} {z : WStore A (Val A) × Free L}
    (hp : p ∈ scA (g.key i) (σ.union κ).val) (sep : Disjoint σ.dom κ.dom)
    (hk : κ ∈ guard (g.inv i)) (hq : q ∈ scA ρ η.val) (hj : Join p q u) (hf : Join u f w)
    (st : Handoff g i ρ w F n z) :
    Join η κ (η.union κ) ∧ ∃ mid sender lock rest whole receiver out,
      (raW A (Val A)).Step (Tree.op ⟨RKind.fork, g.key i⟩) w {n} (Tree.ret n) mid ∧
      sender ∈ scA n σ.val ∧ lock ∈ scA (g.key i) κ.val ∧ lock ∈ g.locks.R i ∧
      Join lock q rest ∧ Join sender rest whole ∧ Join whole f mid ∧
      (raW A (Val A)).Step (Tree.op ⟨RKind.join, (g.key i, ρ)⟩) mid ∅ (Tree.ret ()) z.1 ∧
      receiver ∈ scA (g.key i) (η.union κ).val ∧ Join sender receiver out ∧ Join out f z.1 := by
  obtain ⟨_, mid, fork, sync⟩ := handoff_iff.mp st
  obtain ⟨qf, hqf, hpf⟩ := join_assoc hj hf
  have dis : ∀ y, σ.val y = none ∨ κ.val y = none := fun y => by
    by_cases h : σ.val y = none
    · exact .inl h
    exact .inr (not_ne_iff.mp fun h' => Finset.disjoint_left.mp sep ((σ.hdom y).mpr h) ((κ.hdom y).mpr h'))
  obtain ⟨s, ⟨a, b, ha, hb, hab⟩, he⟩ := fork_owned hp dis hpf fork
  obtain ⟨whole, hs, hw⟩ := join_assoc' he hqf
  obtain ⟨rest, hr, har⟩ := join_assoc hab hs
  obtain ⟨af, haf, hrest⟩ := join_assoc (join_comm har) hw
  obtain ⟨receiver, hc, hcf⟩ := join_owned hq hb (join_comm hr) hrest sync
  obtain ⟨out, ho, hout⟩ := join_assoc' hcf haf
  exact ⟨(separate hq hb (join_comm hr)).2, mid, a, b, rest, whole, receiver, out, fork,
    ha, hb, ⟨rfl, κ.val, hk, hb⟩, hr, har, hw, sync, hc, join_comm ho, hout⟩

end SSA.RALockTranslation.Proofs
