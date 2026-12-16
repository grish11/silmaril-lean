module

public import Silmaril.SSA.FairPools.Ageing.Defs
import Silmaril.Proofs.SSA.FairPools.Ageing.Blocking

/-!
# Synchronization of priorities at a blocking source lock

A negative-priority waiter admits only finitely many rivals with
priority at least as good. No reset or newcomer can replenish them.
-/

public section
universe u
namespace SSA.FairPools.Proofs
open Nom
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {s t : St A S X} {w v : W} {i j : Thr A} {B : Finset A} {ℓ : A}
  {c d : St A S X × W} {p : ℕ → St A S X × W} {a : ℕ → Thr A}

private theorem falling {h : ℕ → Prop} (hu : Often h) (hd : Often (fun k => ¬ h k)) :
    Often (fun k => h k ∧ ¬ h (k+1)) := by
  intro n
  by_contra hn
  obtain ⟨j,hj,hp⟩ := hu n
  have keep (k : ℕ) (hk : j ≤ k) : h k := by
    induction k, hk using Nat.le_induction with
    | base => exact hp
    | succ k hk ih =>
      by_contra hh
      exact hn ⟨k,hj.trans hk,ih,hh⟩
  obtain ⟨k,hk,he⟩ := hd j
  exact he (keep k hk)

private theorem below_zero (z : ℕ → ℤ) (t : ℕ) (hz : ∀ k, t ≤ k → z (k+1) ≤ z k)
    (hd : Often fun k => z (k+1) < z k) : ∃ u, t ≤ u ∧ ∀ k, u ≤ k → z k < 0 := by
  have mono (j k : ℕ) (hj : t ≤ j) (hk : j ≤ k) : z k ≤ z j := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hz k (hj.trans hk)).trans ih
  have reduce (n : ℕ) : ∃ k, t ≤ k ∧ z k ≤ z t - n := by
    induction n with
    | zero => exact ⟨t,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨j,hj,he⟩ := ih
      obtain ⟨k,hk,hl⟩ := hd j
      have := mono j k hj hk
      exact ⟨k+1,by omega,by omega⟩
  obtain ⟨u,hu,he⟩ := reduce ((z t).toNat+1)
  exact ⟨u,hu,fun k hk => lt_of_le_of_lt (mono u k hu hk) (by omega)⟩

private theorem finite_loss {β : Type*} [DecidableEq β] (low : ℕ → Finset β) (pick : ℕ → β) (u : ℕ)
    (hs : ∀ k, u ≤ k → low (k+1) ⊆ (low k).erase (pick k)) (hf : Often fun k => pick k ∈ low k) :
    False := by
  have mono (j k : ℕ) (hj : u ≤ j) (hk : j ≤ k) : low k ⊆ low j := by
    induction k, hk using Nat.le_induction with
    | base => exact subset_rfl
    | succ k hk ih => exact ((hs k (hj.trans hk)).trans (Finset.erase_subset _ _)).trans ih
  classical
  have hex : ∃ m, ∃ k, u ≤ k ∧ (low k).card = m := ⟨_,u,le_rfl,rfl⟩
  obtain ⟨j,hj,he⟩ := Nat.find_spec hex
  obtain ⟨k,hk,hd⟩ := hf j
  have := Finset.card_le_card (hs k (hj.trans hk))
  have := Finset.card_erase_lt_of_mem hd
  have := Finset.card_le_card (mono j k hj hk)
  exact Nat.find_min hex (show (low (k+1)).card < Nat.find hex by omega) ⟨k+1,by omega,rfl⟩

omit [Infinite A] in
private theorem eligible_lock (h : Requests s i ℓ) :
    i ∈ s.enabled ↔ s.lk.val ℓ ≠ some .held := by
  obtain ⟨κ,ht⟩ := h
  rw [St.mem_enabled]
  constructor
  · rintro ⟨_,hu,he⟩
    obtain rfl := Option.some.inj (hu.symm.trans ht)
    exact St.enabledT_acquire_iff.mp he
  · exact fun h => ⟨_,ht,St.enabledT_acquire_iff.mpr h⟩

theorem aged_strong (r : Path M c p a) (ag : Aged p a) :
    Strong (fun n i => i ∈ (p n).1.enabled) a := by
  classical
  let E k := (p k).1.enabled
  let P k := (p k).1.threads
  obtain ⟨z,hz⟩ := ag
  change Ageing P E a z at hz
  intro i hi n
  by_contra hn
  have never (k : ℕ) (hk : n ≤ k) : i ≠ a k := fun eq => hn ⟨k,hk,eq.symm⟩
  have off : Often fun k => i ∉ E k := by
    intro t
    by_contra ht
    obtain ⟨k,hk,ha⟩ := hz.weak i (max n t) (fun k hk => by
      by_contra hm
      exact ht ⟨k,by omega,hm⟩)
    exact never _ (by omega) ha.symm
  have drops : Often fun k => i ∈ E k ∧ i ∉ E (k+1) := falling hi off
  obtain ⟨t,ht,he,hb⟩ := drops n
  obtain ⟨ℓ,⟨κ,hκ⟩,_⟩ := disabled (r.2 t).choose_spec (never t ht) he hb
  have waiting (k : ℕ) (hk : t ≤ k) :
      (p k).1.tree i = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ) := by
    induction k, hk using Nat.le_induction with
    | base => exact hκ
    | succ k hk ih => exact stays (r.2 k).choose_spec (never k (ht.trans hk)) ih (not_ended_acquire ℓ κ)
  have present (k : ℕ) (hk : t ≤ k) : i ∈ P k := St.mem_threads.mpr ⟨_,waiting k hk⟩
  have active (k : ℕ) (hk : t ≤ k) : i ∈ E k ↔ (p k).1.lk.val ℓ ≠ some .held :=
    eligible_lock ⟨_,waiting k hk⟩
  have age (k : ℕ) (hk : t ≤ k) : z (k+1) i = if i ∈ E k then z k i - 1 else z k i := by
    have h := (hz.2 k).2.2.2 i (present (k+1) (by omega))
    rwa [ite_eq_right (not_or.mpr ⟨not_not_intro (present k hk),never k (ht.trans hk)⟩)] at h
  obtain ⟨u,hu,negative⟩ := below_zero (fun k => z k i) t
    (fun k hk => by rw [age k hk]; split <;> omega) (by
      intro j
      obtain ⟨k,hk,he,_⟩ := drops (max j t)
      exact ⟨k,by omega,by dsimp only; rw [age k (by omega),ite_eq_left he]; omega⟩)
  let low k := (P k).filter fun j => Requests (p k).1 j ℓ ∧ z k j ≤ z k i
  refine finite_loss low a u ?_ ?_
  · intro k hk j hj
    obtain ⟨hm,hr,hp⟩ := Finset.mem_filter.mp hj
    have h := (hz.2 k).2.2.2 j hm
    split at h
    · have := negative (k+1) (by omega)
      omega
    · rename_i hx
      obtain ⟨hpres,hne⟩ := not_or.mp hx
      have hj := not_not.mp hpres
      have held := was_request (r.2 k).choose_spec hne hj hr
      have sync : j ∈ E k ↔ i ∈ E k := (eligible_lock held).trans (active k (hu.trans hk)).symm
      refine Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hj,held,?_⟩⟩
      rw [h,age k (hu.trans hk)] at hp
      simp only [sync] at hp
      split at hp <;> omega
  · intro v
    obtain ⟨k,hk,he,hd⟩ := drops (max t v)
    have hc := closes (r.2 k).choose_spec ((active k (by omega)).mp he)
      (not_not.mp (mt (active (k+1) (by omega)).mpr hd))
    exact ⟨k,by omega,Finset.mem_filter.mpr ⟨(hz.2 k).1 (hz.2 k).2.1,hc,(hz.2 k).2.2.1 i he⟩⟩

end SSA.FairPools.Proofs
