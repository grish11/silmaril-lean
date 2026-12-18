module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Defs
public import Silmaril.SSA.KrishnaswamiPoolSides.Std.TokNamed.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolSidesPE.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Std/StageHyp
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Std

open Nom SepAlg Heap
open scoped Pointwise ProdAlg
open _root_.SSA.Designated (Ref.Model.mt_localAct Ref.Model.mt_persAct)
open _root_.SSA.Designated.SC.Std (model mt_equivariant mt_noInvent thr)
open _root_.SSA.SC.Std (tokSame)
open _root_.SSA.Std (base heap_valSwap tokNamed)
open _root_.SSA.Vc314fd3e.SC (Pool.PEHyp)

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_dom_ownEq (π : FinPerm 𝔸) (h : Heap 𝔸) : (π • h).dom = h.dom.map π.toEmbedding :=
  Heap.smul_dom π h

omit [Infinite 𝔸] in
theorem proof_dom_ownSub {a b c : Heap 𝔸} (hj : Join a b c) : a.dom ⊆ c.dom := by
  rw [join_dom hj]; exact Finset.subset_union_left

omit [Infinite 𝔸] in
theorem proof_dom_ownJoin {a b c : Heap 𝔸} (hj : Join a b c) : c.dom ⊆ a.dom ∪ b.dom := by
  rw [join_dom hj]

omit [Infinite 𝔸] in
theorem proof_dom_ownApart {a b c : Heap 𝔸} (hj : Join a b c) : Disjoint a.dom b.dom :=
  (Heap.join_iff.1 hj).1

theorem proof_res_empty_state {A : Type} [Nominal 𝔸 A] {B : Finset 𝔸} {b x : A} {w w' : Heap 𝔸}
    (h : Res.mk B (b, w') = Res.mk ∅ (x, w)) (hB : B ⊆ supp (b, w')) : w' = w :=
  congrArg Prod.snd (res_eq_empty h hB).1

theorem proof_step_ownAct : (k : SSA.Std.SEOpD16) → (v : Ref.TyDen (base 𝔸) (SSA.Std.sigD16.esrc k)) → (w : Heap 𝔸) →
    {O : Set (Res 𝔸 (Ref.TyDen (base 𝔸) (SSA.Std.sigD16.etrg k) × Heap 𝔸))} → SSA.Std.stepD16 k v w = some O →
    {B : Finset 𝔸} → {b : Ref.TyDen (base 𝔸) (SSA.Std.sigD16.etrg k)} → {w' : Heap 𝔸} →
    Res.mk B (b, w') ∈ O → B ⊆ supp (b, w') → w'.dom ⊆ w.dom ∪ B
  | .read, (l : 𝔸), w, O, hstep, B, b, w', hmem, hsub => by
      change (w.val l).map (fun v => ({Res.mk ∅ (v, w)} : Set (Res 𝔸 (Val 𝔸 × Heap 𝔸)))) = some O
        at hstep
      cases e : w.val l with
      | none => rw [e] at hstep; cases hstep
      | some u =>
        rw [e] at hstep
        obtain rfl := Option.some.inj hstep
        rw [proof_res_empty_state (Set.mem_singleton_iff.1 hmem) hsub]
        exact Finset.subset_union_left
  | .write, (l, u), w, O, hstep, B, b, w', hmem, hsub => by
      change (if l ∈ w.dom then some ({Res.mk ∅ (PUnit.unit, w.set l u)} :
        Set (Res 𝔸 (PUnit × Heap 𝔸))) else none) = some O at hstep
      by_cases hl : l ∈ w.dom
      · rw [ite_eq_left hl] at hstep
        obtain rfl := Option.some.inj hstep
        rw [proof_res_empty_state (Set.mem_singleton_iff.1 hmem) hsub, set_dom,
          Finset.insert_eq_of_mem hl]
        exact Finset.subset_union_left
      · rw [ite_eq_right hl] at hstep; cases hstep
  | .alloc, (u : Val 𝔸), w, O, hstep, B, (b : 𝔸), w', hmem, hsub => by
      change some {o | ∃ l, l ∉ supp (𝔸 := 𝔸) w ∧ l ∉ supp (𝔸 := 𝔸) u ∧
        o = Res.mk {l} (l, w.set l u)} = some O at hstep
      obtain rfl := Option.some.inj hstep
      obtain ⟨l, hlw, -, e⟩ := hmem
      obtain ⟨π, hπ, hfix⟩ := Res.mk_eq_mk.1 e.symm
      have hw' : π • w.set l u = w' := congrArg Prod.snd hπ
      have hlB : π l ∈ B := ((hfix l (by
        rw [supp_prod, supp_name]; exact Finset.mem_union_left _ (Finset.mem_singleton_self l))).2).1
        (Finset.mem_singleton_self l)
      intro a ha
      rw [← hw', Heap.smul_dom, set_dom, Finset.mem_map] at ha
      obtain ⟨c, hc, rfl⟩ := ha
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact Finset.mem_union_right _ hlB
      · have hcl : c ≠ l := fun h => hlw (h ▸ dom_subset_supp w hc)
        have hcs : c ∈ supp (𝔸 := 𝔸) (l, w.set l u) := by
          rw [supp_prod]
          refine Finset.mem_union_right _ (dom_subset_supp _ ?_)
          rw [set_dom]; exact Finset.mem_insert_of_mem hc
        have := (hfix c hcs).1 (fun h => hcl (Finset.mem_singleton.1 h))
        show π c ∈ _
        rw [this]; exact Finset.mem_union_left _ hc
  | .free, (l : 𝔸), w, O, hstep, B, b, w', hmem, hsub => by
      change (if l ∈ w.dom then some ({Res.mk ∅ (PUnit.unit, w.erase l)} :
        Set (Res 𝔸 (PUnit × Heap 𝔸))) else none) = some O at hstep
      by_cases hl : l ∈ w.dom
      · rw [ite_eq_left hl] at hstep
        obtain rfl := Option.some.inj hstep
        rw [proof_res_empty_state (Set.mem_singleton_iff.1 hmem) hsub, erase_dom]
        exact (Finset.erase_subset _ _).trans Finset.subset_union_left
      · rw [ite_eq_right hl] at hstep; cases hstep
  | .flip, _, w, O, hstep, B, b, w', hmem, hsub => by
      change some {o | o = Res.mk ∅ (Sum.inl PUnit.unit, w) ∨
        o = Res.mk ∅ (Sum.inr PUnit.unit, w)} = some O at hstep
      obtain rfl := Option.some.inj hstep
      rcases hmem with h | h <;>
        rw [proof_res_empty_state h hsub] <;> exact Finset.subset_union_left

theorem proof_mt_ownAct (a : (model 𝔸).sig.Act) (w : Heap 𝔸) (B : Finset 𝔸) (b : (model 𝔸).sig.Ret a.kind)
    (w' : Heap 𝔸) (hs : (model 𝔸).Mt.ActStep a w B b w') : w'.dom ⊆ w.dom ∪ B := by
  obtain ⟨O, hstep, hmem, hsub, -⟩ := hs
  obtain ⟨k, v⟩ := a
  by_cases hT : SSA.Machine.TStepD16 𝔸 _ _ _ (⟨k, v⟩ : (model 𝔸).sig.Act)
  swap
  · have : (model 𝔸).Mt.step ⟨k, v⟩ w = none := Machine.only_step_not (𝔸 := 𝔸) (M := (model 𝔸).mach.withGhost (Ref.TyDen (model 𝔸).base)) hT w
    rw [this] at hstep; cases hstep
  have hstep' : (model 𝔸).mach.gstep _ k v w = some O := by
    rw [← hstep]; exact (Machine.only_step_of (𝔸 := 𝔸) (M := (model 𝔸).mach.withGhost (Ref.TyDen (model 𝔸).base)) hT w).symm
  rcases k with k | (s | s | s | _)
  · exact proof_step_ownAct k v w hstep' hmem hsub
  · exact hT.elim
  · exact hT.elim
  · obtain rfl := orFault_eq_some hstep'
    obtain ⟨c, w₀, p, -, -, e⟩ := hmem
    obtain ⟨π, hπ, hfix⟩ := Res.mk_eq_mk.1 e.symm
    have hw' : π • w = w' := congrArg Prod.snd hπ
    have : π • w = w := smul_eq_of_fixes_supp (𝔸 := 𝔸) fun n hn => (hfix n (by
      show n ∈ supp (𝔸 := 𝔸) (c, w)
      rw [supp_prod]; exact Finset.mem_union_right _ hn)).1 fun h =>
        (Finset.mem_sdiff.1 h).2 (Finset.mem_union_right _ hn)
    rw [← hw', this]
    exact Finset.subset_union_left
  · exact hT.elim

theorem proof_backHyp_std {Y : Type} [Nominal 𝔸 Y]
    {E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {G : Finset 𝔸}
    (hN : E.Named G) :
    Pool.BackHyp (model 𝔸).Mt (thr 𝔸).sem E Heap.dom G where
  w1 := Heap.w1
  pers := fun a => SSA.Designated.Ref.Model.mt_persAct (I := model 𝔸) SSA.Std.localActD16 Heap.w1 a
  loc := fun a => Ref.Model.mt_localAct SSA.Std.localActD16 Heap.w1 a
  noInv := mt_noInvent
  equiv := mt_equivariant
  semEq := (thr 𝔸).sem_smul
  valSwap := heap_valSwap
  ownEq := proof_dom_ownEq
  ownSupp := dom_subset_supp
  ownSub := fun _ _ _ hj => proof_dom_ownSub hj
  ownJoin := fun _ _ _ hj => proof_dom_ownJoin hj
  ownAct := proof_mt_ownAct
  tokNamed := tokNamed 𝔸
  tokSame := tokSame 𝔸
  named := hN

theorem proof_pEHyp_std : Pool.PEHyp (model 𝔸).Mt (thr 𝔸).sem Heap.dom where
  w1 := Heap.w1
  loc := fun a => Ref.Model.mt_localAct SSA.Std.localActD16 Heap.w1 a
  pers := fun a => SSA.Designated.Ref.Model.mt_persAct (I := model 𝔸) SSA.Std.localActD16 Heap.w1 a
  equiv := mt_equivariant
  noInv := mt_noInvent
  semEq := (thr 𝔸).sem_smul
  valSwap := heap_valSwap
  ownApart := fun _ _ _ hj => proof_dom_ownApart hj
  ownSupp := dom_subset_supp

theorem proof_fwdHyp_std {Y Z Zr : Type} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
    {E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml →
      Tree (thrSigF 𝔸 (thr 𝔸).Fml (model 𝔸).sig).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 (thr 𝔸).Fml (model 𝔸).sig).R Y}
    {Jr : Zr → Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml → Prop}
    (hN : E.Named G)
    (htight : ∀ (q : E.Q) (B N : Finset 𝔸) (l : Pool.MvLbl 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y) (acc : Bool)
      (q' : E.Q), E.move q B N l acc q' → N = B)
    (hfEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (htEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, τz (π • z) = π • τz z)
    (hdEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, d (π • z) = π • d z)
    (hjEq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z p, Jr z p → Jr (π • z) (π • p))
    (hres : ∀ (z : Zr) (p : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml) (π : FinPerm 𝔸), Jr z p →
      (∀ a ∈ G ∪ supp (𝔸 := 𝔸) (τz z) ∪ supp (𝔸 := 𝔸) p, π a = a) → Rs (τz z) p (π • d z)) :
    Pool.FwdHyp (model 𝔸).Mt (thr 𝔸).sem E Heap.dom G Rs F τz d Jr where
  back := proof_backHyp_std hN
  tight := htight
  fEq := hfEq
  tEq := htEq
  dEq := hdEq
  jEq := hjEq
  res := hres

end

end SSA.V76b54c82.SC.Std
