module

public import Silmaril.SSA.MergeRuns.Pool.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms

/-! Silmaril applications to Neel Krishnaswami's standard model of *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.MergeRuns.Proofs
open Nom SepAlg Machine SSA.Std
open Silmaril.SSA.SpawnLaws (PoolFault)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {D : Finset 𝔸} {l : 𝔸} {h g p u w : Heap 𝔸} {e : (model 𝔸).T X}
  {t : (model 𝔸).T Y} {L : (model 𝔸).T Y → Heap 𝔸 → Prop}

theorem write_atom (hl : l ∈ h.dom) (v : Val 𝔸) (se : Supports (↑D : Set 𝔸) e) :
    Atom (model 𝔸).Mt ((writeT l v).bind fun _ => e) h e (h.set l v) := by
  constructor
  · intro g w w' j j' _
    have eq := join_func j' (Heap.join_set j (Heap.not_mem_right j hl) v)
    have st := (step_write_iff (x := PUnit.unit)).mpr ⟨mem_dom_left j hl, rfl, eq⟩
    exact st.op_bind (fun π hπ _ => se π hπ) (Finset.disjoint_empty_left D)
  · refine ⟨writeA l v, _, rfl, ?_⟩
    intro g w j
    refine ⟨?_, fun st => ?_⟩
    · intro hf
      exact write_ne_none_of (mem_dom_left j hl) v ((mt_step .write (l, v) w).symm.trans hf)
    · obtain ⟨_, rfl, rfl⟩ := step_write_iff.mp st
      exact ⟨rfl, rfl, Heap.join_set j (Heap.not_mem_right j hl) v⟩

theorem free_atom (hl : l ∈ h.dom) (se : Supports (↑D : Set 𝔸) e) :
    Atom (model 𝔸).Mt ((freeT l).bind fun _ => e) h e (h.erase l) := by
  constructor
  · intro g w w' j j' _
    have eq := join_func j' (Heap.join_erase j hl)
    have st := (step_free_iff (x := PUnit.unit)).mpr ⟨mem_dom_left j hl, rfl, eq⟩
    exact st.op_bind (fun π hπ _ => se π hπ) (Finset.disjoint_empty_left D)
  · refine ⟨freeA l, _, rfl, ?_⟩
    intro g w j
    refine ⟨?_, fun st => ?_⟩
    · intro hf
      exact free_ne_none_of (mem_dom_left j hl) ((mt_step .free l w).symm.trans hf)
    · obtain ⟨_, rfl, rfl⟩ := step_free_iff.mp st
      exact ⟨rfl, rfl, Heap.join_erase j hl⟩

theorem write_free_pool (hl : l ∈ h.dom) (v : Val 𝔸) (hh : supp h ⊆ D)
    (se : Supports (↑D : Set 𝔸) e) (hL : (model 𝔸).Mt.PersInv L) (ht : L t p)
    (hp : Join p u g) (hw : Join h g w) :
    let M := (model 𝔸).Mt
    let d := (freeT l).bind fun _ => e
    let c := (writeT l v).bind fun _ => d
    (∀ B y z w', M.PExits D c t w B y z w' ↔ M.PExits D d t w B y z w') ∧
      (PoolFault M false D c t w ↔ PoolFault M false D d t w) ∧ (M.PDiv D c t w ↔ M.PDiv D d t w) := by
  have sl := supports_freeT (hh (Heap.dom_subset_supp h hl))
  have sd : Supports (↑D : Set 𝔸) ((freeT l).bind fun _ => e) := by
    rw [← Set.union_self (↑D : Set 𝔸)]
    exact Tree.supports_bind sl (fun π hπ _ => se π hπ)
  have eq : (h.set l v).dom = h.dom := by simp [hl]
  have b := free_atom (eq.symm ▸ hl) se
  rw [erase_set_eq] at b
  exact Atom.pool (write_atom hl v sd) b (free_atom hl se)
    (.inl (room_of_dom_subset eq.ge)) (fun g fit => room_of_dom_subset eq.le g fit.1)
    Heap.w1 hL hh ((Heap.supp_erase_subset h l).trans hh) ht hp hw

theorem double_free (hl : l ∈ w.dom) (v : Val 𝔸) (D : Finset 𝔸) (t : (model 𝔸).T Y) :
    let d := (freeT l).bind fun _ => freeT l
    PoolFault (model 𝔸).Mt false D ((writeT l v).bind fun _ => d) t w ∧
      PoolFault (model 𝔸).Mt false D d t w := by
  dsimp only
  have sf := supports_freeT (Finset.mem_singleton_self l)
  have fault : ∀ (T : Finset 𝔸) (h : Heap 𝔸), l ∈ h.dom →
      PoolFault (model 𝔸).Mt false T ((freeT l).bind fun _ => freeT l) t h := by
    intro T h own
    have a := free_atom own sf
    refine ⟨_, _, _, .step (.left (Mobile.alone a.mobile)) (Finset.disjoint_empty_left _) (.refl _ _ _ _),
      by simp, .inl ⟨freeA l, _, rfl, ?_⟩⟩
    refine (mt_step .free l _).trans ?_
    exact (Std.step_free l (h.erase l)).trans (ite_eq_right (by simp))
  have se : Supports (↑({l} : Finset 𝔸) : Set 𝔸) ((freeT l).bind fun _ => freeT l) := by
    rw [← Set.union_self (↑({l} : Finset 𝔸) : Set 𝔸)]
    exact Tree.supports_bind sf (fun π hπ _ => sf π hπ)
  have a := write_atom hl v se
  obtain ⟨_, _, _, hr, _, bad⟩ := fault (D ∪ ∅) (w.set l v) (by simp)
  exact ⟨⟨_, _, _, .step (.left (Mobile.alone a.mobile)) (Finset.disjoint_empty_left D) hr, by simp, bad⟩,
    fault D w hl⟩

end SSA.MergeRuns.Proofs
