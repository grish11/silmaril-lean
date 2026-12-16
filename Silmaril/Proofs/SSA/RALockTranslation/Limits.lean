module

public import Silmaril.SSA.RALockTranslation.Compare.Thms

/-! Limits of the index and assertion language of Neel Krishnaswami's
original RA view locks, §§9.4(d), 11.4. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA Machine SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]

omit [Infinite A] in
private theorem initial_pair {l ρ : A} (h : Heap A) (hl : l ∉ h.dom) (hn : l ≠ ρ) :
    Join (initial {l} Heap.empty) (initial {ρ} h) (initial {l, ρ} h) := by
  have he : Heap.union Heap.empty h = h := Heap.ext_val (funext fun x => by simp [Heap.union, Heap.empty])
  have hj := initial_join {l} {ρ} Heap.empty h (by simp [Heap.empty, hl, hn])
  simpa only [he, Finset.singleton_union] using hj

/-- Indexing exact lock parts by *every* possible view key fails even
functionality. The same heap with two zero views admits both answers. -/
theorem indexed_not_functional (G : Set (Heap A)) (hG : G.Nonempty)
    (F : Fam A A (WStore A (Val A))) (hf : ∀ l, pre l G ⊆ F.sat l) : ¬ F.Functional := by
  obtain ⟨h, hh⟩ := hG
  obtain ⟨l, hl⟩ := Finset.exists_notMem h.dom
  obtain ⟨ρ, hρ⟩ := Finset.exists_notMem (insert l h.dom)
  have hn : ρ ≠ l := fun e => hρ (by simp [e])
  have hr : ρ ∉ h.dom := fun he => hρ (Finset.mem_insert_of_mem he)
  let init (D : Finset A) (k : Heap A) : WStore A (Val A) := ⟨initial D k, initial_wf D k⟩
  have j : Join (init {l} Heap.empty) (init {ρ} h) (init {l, ρ} h) := initial_pair h hl hn.symm
  have k : Join (init {ρ} Heap.empty) (init {l} h) (init {l, ρ} h) := by
    rw [Finset.pair_comm]
    exact initial_pair h hr hn
  have sat (t : A) (ht : t ∉ h.dom) : init {t} h ∈ F.sat t :=
    hf t ⟨h, hh, initial_sc t h (not_ne_iff.mp (mt (h.hdom t).mpr ht))⟩
  exact fun fn => hn (fn j k (sat ρ hr) (sat l hl))

omit [DecidableEq A] [Infinite A] [Nominal A V] in
/-- Exact ownership projects a unique heap even when old messages differ. -/
theorem sc_unique {p : Store A V} {l : A} {σ κ : A → Option V}
    (hp : SC p l σ) (hq : SC p l κ) : σ = κ := by
  classical
  obtain ⟨U, hu, hl, hs⟩ := hp
  obtain ⟨T, ht, hl', hk⟩ := hq
  cases hu.symm.trans ht
  funext x
  by_cases he : x = l
  · subst x
    exact hl.trans hl'.symm
  rcases hs x he with ⟨ha, hp⟩ | ⟨u, H, _, ha, hp, _, hm⟩ <;>
    rcases hk x he with ⟨hb, hq⟩ | ⟨v, J, _, hb, hq, _, hm'⟩
  · exact ha.trans hb.symm
  · cases hp.symm.trans hq
  · cases hp.symm.trans hq
  · cases hp.symm.trans hq
    cases hm.symm.trans hm'
    exact ha.trans hb.symm

/-- With exact ownership, family membership sees only the current heap. -/
theorem lock_observes_heap {Srt : Type} {El : Srt → Type} [∀ i, Nominal A (El i)]
    (I : HInv A V) (s : Srt) (e a : El s) {l : A} {p : WStore A V} {σ : A → Option V}
    (hp : p ∈ scA l σ) : p ∈ (viewLock I l s e).sat a ↔ a = e ∧ I.pred σ := by
  constructor
  · rintro ⟨h, κ, hk, hq⟩
    exact ⟨h, sc_unique hq hp ▸ hk⟩
  · rintro ⟨h, hi⟩
    exact ⟨h, σ, hi, hp⟩

/-- Two realizations of the same heap disagree on the history protocol
requiring every payload to be one. No viewLock can distinguish them. -/
theorem indistinguishable {l x : A} (hl : l ≠ x) :
    let σ := (Heap.single x (.num 1)).val
    let P := SeparationComparison.History.Shared x (fun v : Val A => v = .num 1)
    ∃ p q : WStore A (Val A), p ∈ scA l σ ∧ q ∈ scA l σ ∧ p ∈ P ∧ q ∉ P := by
  let h (n : ℕ) := Heap.single x (Val.num n)
  let u (n : ℕ) : WStore A (Val A) := ⟨initial {l} (h n), initial_wf _ _⟩
  let H (n : ℕ) : Hist A (Val A) := Hist.empty.add 0 (.num n, View.zero)
  have hc (n : ℕ) : u n ∈ scA l (h n).val := initial_sc l _ (by simp [h, Heap.single_val, hl])
  have hu (n : ℕ) : (u n).val.val l = some (.view View.zero) := by simp [u, initial]
  have hx (n : ℕ) : (u n).val.val x = some (.hist (H n)) := by
    simp [u, initial, h, H, Heap.single_val, hl.symm]
  obtain ⟨B, _, q, st⟩ := operation_exists (⟨.write, (l, x, .num 1)⟩ : (raSig A (Val A)).Act)
    (sub_step_ne_none.mpr (write_ne_none_iff.mpr ⟨_, _, hu 0, hx 0⟩))
  obtain ⟨O, _, ho, hm, hb, _⟩ := (Step.of_sub st).node_inv
  rw [RA.step_write] at ho
  have hs := SC.write (hc 0) (relStep_mem ho hm hb).2
  have he : upd (h 0).val x (some (.num 1)) = (h 1).val := by
    funext y
    by_cases hy : y = x <;> simp [upd, h, Heap.single_val, hy]
  rw [he] at hs
  refine ⟨u 1, q, hc 1, hs, ⟨H 1, hx 1, ?_⟩, ?_⟩
  · intro t v T ht
    by_cases e : t = 0
    · subst t
      rw [show (H 1).msg 0 = some _ from Hist.add_msg_self _ _ _] at ht
      cases ht
      exact ⟨rfl, rfl⟩
    rw [show (H 1).msg t = none from Hist.add_msg_ne _ _ e] at ht
    cases ht
  rintro ⟨J, hJ, hvalid⟩
  obtain ⟨K, hv⟩ := visible_in_frame (hc 0) (x := x) (v := .num 0)
    (by simp [h, Heap.single_val]) (join_emp _)
  obtain ⟨_, _, _, hk, _⟩ := id hv
  cases hk.symm.trans (hx 0)
  obtain ⟨_, t, ht, _, _, _, _, _, hnew, _⟩ := publish hv (hu 0) st
  cases hJ.symm.trans hnew
  have old : ((H 0).add t (.num 1, View.zero.set x t)).msg 0 = some (.num 0, View.zero) := by
    rw [Hist.add_msg_ne _ _ (ne_of_lt (show 0 < t from ht))]
    exact Hist.add_msg_self _ _ _
  cases (hvalid _ _ _ old).1

end SSA.RALockTranslation.Proofs
