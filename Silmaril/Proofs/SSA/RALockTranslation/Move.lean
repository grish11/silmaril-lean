module

public import Silmaril.SSA.RALockTranslation.Move.Defs

/-! Exact store and ownership effects of a view transfer in Neel
Krishnaswami's well-formed RA machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine

variable {A : Type} [DecidableEq A] [Infinite A]
  {l τ n x : A} {U T : View A} {H : Hist A (Val A)} {v : Val A}
  {w z : WStore A (Val A)}

/-- Take the temporary key outside any prescribed finite set. -/
theorem copyJoin_exists (hu : w.val.val τ = some (.view U)) (ht : w.val.val l = some (.view T))
    (D : Finset A) : ∃ n z, Disjoint {n} D ∧ CopyJoin τ l w n z := by
  obtain ⟨n, p, hd, hf⟩ := fork_avoiding D hu
  obtain ⟨_, fresh, hp⟩ := fork_copy hu hf
  have hn : l ≠ n := fun e => fresh (e ▸ Store.mem_supp_of_val ht)
  have hdst : p.val.val l = some (.view T) := by rw [hp, Store.put_val_ne _ _ hn, ht]
  have hsrc : p.val.val n = some (.view U) := by rw [hp, Store.put_val_self]
  obtain ⟨C, _, z, hj⟩ := operation_exists _ (sub_step_ne_none.mpr
    (join_ne_none_iff.mpr ⟨hn, _, _, hdst, hsrc⟩))
  obtain rfl := (join_views hdst hsrc hj).1
  exact ⟨n, z, hd, p, hf, hj⟩

/-- The temporary view disappears. Only the destination changes.
All histories and all other keys survive literally. -/
theorem copyJoin_store (hu : w.val.val τ = some (.view U)) (ht : w.val.val l = some (.view T))
    (st : CopyJoin τ l w n z) :
    n ∉ supp (𝔸 := A) w.val ∧ z.val = w.val.put l (some (.view (T ⊔ U))) := by
  obtain ⟨p, hf, hj⟩ := st
  obtain ⟨_, fresh, hp⟩ := fork_copy hu hf
  have hn : l ≠ n := fun e => fresh (e ▸ Store.mem_supp_of_val ht)
  have hdst : p.val.val l = some (.view T) := by rw [hp, Store.put_val_ne _ _ hn, ht]
  have hsrc : p.val.val n = some (.view U) := by rw [hp, Store.put_val_self]
  have h : p.val.put n none = w.val := by
    refine Store.ext_val (funext fun a => ?_)
    by_cases he : a = n
    · rw [he, Store.put_val_self, Store.val_eq_none fresh]
    rw [Store.put_val_ne _ _ he, hp, Store.put_val_ne _ _ he]
  exact ⟨fresh, by rw [(join_views hdst hsrc hj).2.2, h]⟩

/-- A location current at the source becomes current at the
destination. Well-formedness rules out overshooting the last message. -/
theorem copyJoin_visible (hv : Visible w τ x H v) (ht : w.val.val l = some (.view T))
    (st : CopyJoin τ l w n z) : Visible z l x H v := by
  obtain ⟨U, M, hu, hh, hl, hm⟩ := hv
  have eq := (copyJoin_store hu ht st).2
  have ne : x ≠ l := fun e => by rw [e, ht] at hh; cases hh
  have ts : (T ⊔ U).ts x = U.ts x := by
    rw [View.sup_ts, max_eq_right (hl.2 _ (w.property _ _ _ ht rfl x H hh))]
  exact ⟨T ⊔ U, M, by rw [eq, Store.put_val_self], by rw [eq, Store.put_val_ne _ _ ne, hh],
    ts.symm ▸ hl, ts.symm ▸ hm⟩

/-- Move any separated subheap h, retaining the exact sender and
receiver keys and the same external frame in this execution. -/
theorem copyJoin_owned {h k j : Heap A} {p q u f : WStore A (Val A)}
    (sep : Disjoint h.dom k.dom) (hp : p ∈ scA τ (h.union k).val)
    (hq : q ∈ scA l j.val) (hj : Join p q u) (hf : Join u f w) (st : CopyJoin τ l w n z) :
    Join h j (h.union j) ∧ ∃ s ∈ star (scA τ k.val) (scA l (h.union j).val), Join s f z := by
  obtain ⟨_, fork, sync⟩ := st
  obtain ⟨qf, hqf, hpf⟩ := join_assoc hj hf
  have dis : ∀ y, h.val y = none ∨ k.val y = none := fun y => by
    by_cases e : h.val y = none
    · exact .inl e
    exact .inr (not_ne_iff.mp fun e' => Finset.disjoint_left.mp sep ((h.hdom y).mpr e) ((k.hdom y).mpr e'))
  obtain ⟨m, ⟨a, b, ha, hb, hab⟩, hm⟩ := fork_owned hp dis hpf fork
  obtain ⟨whole, hs, hw⟩ := join_assoc' hm hqf
  obtain ⟨rest, hr, hbr⟩ := join_assoc (join_comm hab) hs
  obtain ⟨bf, hbf, hrest⟩ := join_assoc (join_comm hbr) hw
  obtain ⟨recv, hc, hcf⟩ := join_owned ha hq hr hrest sync
  obtain ⟨out, ho, hout⟩ := join_assoc' hcf hbf
  exact ⟨(separate ha hq hr).2, out, ⟨b, recv, hb, hc, join_comm ho⟩, hout⟩

end SSA.RALockTranslation.Proofs
