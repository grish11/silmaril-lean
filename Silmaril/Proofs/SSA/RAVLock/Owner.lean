module

public import Silmaril.SSA.RAVLock.Defs

/-! Uniqueness of the slot containing a whole cell. -/

public section

namespace SSA.RAV.Lock.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}} {W F X : Type}
  [NomSepAlg A W] [Nominal A F] {s : Cfg A S W F X} {g p q r z : Part A W F}
  {root t l k : A} {v : Views A} {c : Tree (thrSigF A F S).R X} {R : F}

theorem hasJoin (e : Join p q r) : Has r l ↔ Has p l ∨ Has q l := by
  unfold Has
  rw [FMap.join_dom e.2.2.1, Finset.mem_union]

omit [Infinite A] [Nominal A F] in
theorem hasHdl (a : A) (Q : F) : ¬ Has (hdl W a Q) l :=
  FMap.not_mem_dom_iff.mpr rfl

omit [Infinite A] [Nominal A F] in
theorem hasCell (cl : LCell F) : Has (SSA.cell W k cl) l ↔ l = k := by
  simp [Has, SSA.cell]

private theorem onlySlot {i j : Slot A} (prod : BigJoin (s.part g) s.slots z)
    (hi : i ∈ s.slots) (hj : j ∈ s.slots)
    (whole : (s.part g i).2.2.1.val l = some (LCell.full false R))
    (hf : Has (s.part g j) l) : j = i := by
  by_contra hn
  obtain ⟨_, _, _, hje, _, hiE⟩ := BigJoin.take2 hi hj (Ne.symm hn) prod
  obtain ⟨d, hd⟩ := FMap.mem_dom_iff.mp ((hasJoin hje).mpr (.inl hf))
  obtain ⟨_, hh, _⟩ := FMap.join_val_some (join_comm hiE).2.2.1 hd whole
  exact LCell.not_cjoin_full hh

theorem whole {U : RA.View A} (prod : BigJoin (s.part g) s.slots z)
    (hc : Carrier root v s l U) (ht : s.pool.val t = some (c, p))
    (hw : Sub (SSA.cell W l (LCell.full false R)) p) : U ≤ v.view (untid root t) := by
  have hi := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht)
  have he : (s.part g (.thr t)).2.2.1.val l = some (LCell.full false R) := by
    rw [Cfg.part_thr_of ht]
    exact cell_full_sub hw
  cases hc with
  | thread hu hf hv =>
    have hj := Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some hu)
    have hh := onlySlot prod hi hj he (by rw [Cfg.part_thr_of hu]; exact hf)
    cases Slot.thr.inj hh
    exact hv
  | stopped hu hf _ =>
    have hj := Cfg.ent_mem_slots.mpr (FMap.mem_dom_of_eq_some hu)
    have hh := onlySlot prod hi hj he (by rw [Cfg.part_ent_of hu]; exact hf)
    cases hh
  | lock hu hf _ =>
    have hj := Cfg.lock_mem_slots.mpr (FMap.mem_dom_of_eq_some hu)
    have hh := onlySlot prod hi hj he (by rw [Cfg.part_lock_of hu]; exact hf)
    cases hh

end SSA.RAV.Lock.Proofs
