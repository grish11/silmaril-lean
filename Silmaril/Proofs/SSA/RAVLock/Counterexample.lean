module

public import Silmaril.SSA.RAVLock.Defs
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-! An arbitrary good annotation can forget the history of a publication. -/

public section

namespace SSA.RAV.Lock.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

theorem arbitrary {A : Type} [DecidableEq A] [Infinite A] (t a : A) (hne : a ≠ t) :
    ∃ (D : Finset A) (u : St A (Std.asigD16 A) Unit × Views A)
      (s : Cfg A (Std.asigD16 A) (Heap A) Unit Unit) (p r : Part A (Heap A) Unit)
      (c : Tree (thrSigF A Unit (Std.asigD16 A)).R Unit),
      RInv (over A) (fun _ : Unit => {emp}) t emp D u emp s ∧
      s.lk.val a = some (Unit.unit, .free r) ∧ s.pool.val t = some (c, p) ∧
      Sub (SSA.cell (Heap A) a (LCell.full false Unit.unit)) p ∧
      ¬ u.2.lock a ≤ u.2.view (untid t t) := by
  let H := over A
  let sem : Unit → Set (Part A (Heap A) Unit) := fun _ => {emp}
  let c : Tree (thrSigF A Unit (Std.asigD16 A)).R Unit :=
    newlockN Unit.unit fun l => destroyN l (Tree.ret Unit.unit)
  have hs : SafeRetRev (Std.machD16 A) sem ∅ c ((H.erase emp, emp) : Part A (Heap A) Unit) := by
    rw [H.erase_emp]
    exact safeD_newlock_destroy_ret (fun _ _ _ h h' _ _ => h.trans h'.symm)
      (show emp ∈ sem Unit.unit from rfl) (join_emp emp) (fun _ _ => rfl)
      (fun π _ => Tree.smul_ret π _)
  have hi := safeRet_rinv hs (join_emp (emp : Mem A)) (H.cur_emp RA.View.zero) t
  rw [H.erase_emp] at hi
  let s := Cfg.closed t c (emp : Part A (Heap A) Unit)
  have hp : s.pool.val t = some (c, emp) := FMap.val_single_self _ _
  obtain ⟨τ, hF⟩ := hi.rel.whole
  obtain ⟨r, _, p', _, hj, hst⟩ := can_newlock_parts (ℓ := a) hF hp (hi.rel.safe _ _ _ hp) rfl
  have hrel := hi.rel.of_step hst (by simp [hne]) (hst.whole hF (not_base_node hp)) fun hsup =>
    ((hi.rel.corr.mono3 _ _).setThr (St.main_mem_threads _) hp _ _
      (hsup _ _ _ (FMap.val_insert_self _ _ _))).setLock (by simp) Unit.unit (.free r)
  let v := (Views.init (RA.View.zero : RA.View A)).setLock a (RA.View.zero.set t 1)
  refine ⟨_, (_, v), _, p', r, _, ⟨hrel, ?_⟩, FMap.val_insert_self _ _ _,
    FMap.val_insert_self _ _ _, Sub.of_join_right hj, ?_⟩
  · obtain ⟨_, hf⟩ := hrel.whole
    refine ⟨fun _ _ _ ht => H.curAt_of_whole (H.cur_emp _) (hf.sub_thr ht), ?_, ?_⟩
    · intro l R w hw
      have he : w = emp := hf.good.free l R w hw
      rw [he]; exact H.curAt_emp _ _
    · intro a Q w hw
      have he : w = emp := hf.good.stopped a Q w hw
      rw [he]; exact H.curAt_emp _ _
  · change ¬ v.lock a ≤ v.view (untid (t : A) t)
    rw [untid_self, show v.lock a = RA.View.zero.set t 1 from Views.lock_setLock_self _ _ _]
    intro h
    have h0 : (RA.View.zero.set t 1).ts t ≤ RA.View.zero.ts (t : A) := h t
    simp at h0

end SSA.RAV.Lock.Proofs
