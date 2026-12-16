module

public import Silmaril.SSA.FairPools.Ageing.Defs
import Silmaril.Proofs.SSA.FairPools.Ageing.Effects
import Silmaril.SSA.Krishnaswami.Thread.PoolNom.Thms

/-! A live thread can lose eligibility only through a competing acquisition. -/

public section
universe u
namespace SSA.FairPools.Proofs
open Nom
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s t : St A S X} {w v : W} {i j : Thr A} {B : Finset A} {ℓ : A}
  {c d : St A S X × W} {p : ℕ → St A S X × W} {a : ℕ → Thr A}

private theorem other (e : Edit s i t) (hn : j ≠ i) (hm : j ∈ s.threads) :
    t.tree j = s.tree j ∨ t.tree j = none ∧ ∃ u, s.tree j = some u ∧ Ended u := by
  cases e with
  | base | free | hold | destroy => exact Or.inl (St.tree_setTree_of_ne hn _)
  | detach => exact Or.inl ((St.tree_detach _ _ _).trans (St.tree_setTree_of_ne hn _))
  | fork u b v hf =>
    have hj : j ≠ Sum.inl b := fun h =>
      hf (St.thr_dom_subset (supp_supports s) (St.inl_mem_threads.mp (h ▸ hm)))
    exact Or.inl ((St.tree_addThr_of_ne hj _).trans (St.tree_setTree_of_ne hn _))
  | drop u b hr =>
    by_cases eq : j = Sum.inl b
    · subst j
      exact Or.inr ⟨St.tree_dropThr_self _ _, (St.joinReady_iff.mp hr).2⟩
    exact Or.inl ((St.tree_dropThr_of_ne eq).trans (St.tree_setTree_of_ne hn _))

theorem stays {u} (e : Round M c i B d) (hn : j ≠ i) (ht : c.1.tree j = some u)
    (hu : ¬ Ended u) : d.1.tree j = some u := by
  rcases other (edit e) hn (St.mem_threads.mpr ⟨_,ht⟩) with eq | ⟨_,_,hv,he⟩
  · exact eq.trans ht
  exact (hu (Option.some.inj (hv.symm.trans ht) ▸ he)).elim

theorem was_request (e : Round M c i B d) (hn : j ≠ i) (hm : j ∈ c.1.threads)
    (h : Requests d.1 j ℓ) : Requests c.1 j ℓ := by
  obtain ⟨κ,ht⟩ := h
  rcases other (edit e) hn hm with eq | ⟨eq,_⟩
  · exact ⟨κ,eq.symm.trans ht⟩
  cases eq.symm.trans ht

theorem closes (r : Round M c i B d) (ho : c.1.lk.val ℓ ≠ some .held)
    (hc : d.1.lk.val ℓ = some .held) : Requests c.1 i ℓ := by
  obtain ⟨s,w⟩ := c
  obtain ⟨t,v⟩ := d
  dsimp only at ho hc ⊢
  cases edit r with
  | base | fork | drop | detach =>
    simp only [St.lk_addThr,St.lk_dropThr,St.lk_detach,St.lk_setTree] at hc
    exact (ho hc).elim
  | free u l | destroy u l =>
    by_cases e : ℓ = l <;> simp [St.lk_setLock,St.lk_dropLock,St.lk_setTree,e,ho] at hc
  | hold u l h =>
    by_cases e : ℓ = l
    · exact e.symm ▸ h
    simp [St.lk_setLock,St.lk_setTree,e,ho] at hc

private theorem join_back (e : Edit s i t) (hi : s.Enabled i) {a : A}
    (ha : a ∈ supp s) (hw : t.JoinWait a) : s.JoinWait a := by
  have go (u) (h : (s.setTree i u).JoinWait a) : s.JoinWait a := by
    obtain ⟨hm,v,hv,he⟩ := St.joinWait_iff.mp h
    rw [St.mode_setTree] at hm
    refine St.joinWait_iff.mpr ⟨hm,?_⟩
    by_cases eq : Sum.inl a = i
    · obtain ⟨_,ht,hn,_⟩ := hi
      exact ⟨_,eq.symm ▸ ht,hn⟩
    rw [St.tree_setTree_of_ne eq] at hv
    exact ⟨v,hv,he⟩
  cases e with
  | base | free | hold | destroy => exact go _ hw
  | fork u b v hf =>
    have ne : a ≠ b := fun h => hf (h ▸ ha)
    rw [St.joinWait_iff, St.mode_addThr_of_ne ne, St.tree_addThr_of_ne (fun e => ne (Sum.inl.inj e))] at hw
    exact go u (St.joinWait_iff.mpr hw)
  | drop u b _ =>
    rw [St.joinWait_iff] at hw
    by_cases eq : a = b
    · rw [eq,St.mode_dropThr_self] at hw
      cases hw.1
    rw [St.mode_dropThr_of_ne eq,St.tree_dropThr_of_ne (fun e => eq (Sum.inl.inj e))] at hw
    exact go u (St.joinWait_iff.mpr hw)
  | detach u b =>
    by_cases eq : a = b
    · subst b
      have hm := FMap.mem_dom_of_eq_some hw.choose_spec.1
      rw [St.thr_dom_detach] at hm
      rw [St.joinWait_iff,St.mode_detach_self hm] at hw
      cases hw.1
    rw [St.joinWait_iff, St.mode_detach_of_ne eq, St.tree_detach] at hw
    exact go u (St.joinWait_iff.mpr hw)

theorem disabled (r : Round M c i B d) (hn : j ≠ i) (he : j ∈ c.1.enabled) (hb : j ∉ d.1.enabled) :
    ∃ ℓ, Requests c.1 j ℓ ∧ Requests c.1 i ℓ := by
  obtain ⟨u,ht,hu⟩ := St.mem_enabled.mp he
  have ht' := stays r hn ht hu.1
  by_contra h
  refine hb (St.mem_enabled.mpr ⟨u,ht',hu.1,?_,?_⟩)
  · intro ℓ κ eq held
    exact h ⟨ℓ,⟨κ,eq ▸ ht⟩,closes r (hu.2.1 ℓ κ eq) held⟩
  · intro a κ eq hw
    have hs := St.supports_tree (supp_supports c.1) ht
    rw [eq] at hs
    have ha : supp (𝔸 := A) a ⊆ supp c.1 := supp_subset (Tree.supports_node_arg hs)
    rw [supp_name] at ha
    exact hu.2.2 a κ eq (join_back (edit r) (St.mem_enabled.mp r.1) (ha (Finset.mem_singleton_self _)) hw)

end SSA.FairPools.Proofs
