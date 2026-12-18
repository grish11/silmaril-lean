module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Defs
public import Silmaril.SSA.KrishnaswamiPoolSides.Std.TokNamed.Thms
public import Silmaril.SSA.KrishnaswamiUnifForward.Thread.PoolSidesPE.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Std.StageHyp

/- Neel Krishnaswami · SSA-v2 · SC/Std/StageHyp
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Std

open Nom SepAlg Heap
open scoped Pointwise ProdAlg
open _root_.SSA.Designated.SC.Std (model thr)
open _root_.SSA.Std (base)
open _root_.SSA.Vc314fd3e.SC (Pool.PEHyp)

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem dom_ownEq (π : FinPerm 𝔸) (h : Heap 𝔸) : (π • h).dom = h.dom.map π.toEmbedding :=
  proof_dom_ownEq π h

omit [Infinite 𝔸] in
theorem dom_ownSub {a b c : Heap 𝔸} (hj : Join a b c) : a.dom ⊆ c.dom :=
  proof_dom_ownSub hj

omit [Infinite 𝔸] in
theorem dom_ownJoin {a b c : Heap 𝔸} (hj : Join a b c) : c.dom ⊆ a.dom ∪ b.dom :=
  proof_dom_ownJoin hj

omit [Infinite 𝔸] in
theorem dom_ownApart {a b c : Heap 𝔸} (hj : Join a b c) : Disjoint a.dom b.dom :=
  proof_dom_ownApart hj

theorem res_empty_state {A : Type} [Nominal 𝔸 A] {B : Finset 𝔸} {b x : A} {w w' : Heap 𝔸}
    (h : Res.mk B (b, w') = Res.mk ∅ (x, w)) (hB : B ⊆ supp (b, w')) : w' = w :=
  proof_res_empty_state h hB

theorem step_ownAct : (k : SSA.Std.SEOpD16) → (v : Ref.TyDen (base 𝔸) (SSA.Std.sigD16.esrc k)) → (w : Heap 𝔸) →
    {O : Set (Res 𝔸 (Ref.TyDen (base 𝔸) (SSA.Std.sigD16.etrg k) × Heap 𝔸))} → SSA.Std.stepD16 k v w = some O →
    {B : Finset 𝔸} → {b : Ref.TyDen (base 𝔸) (SSA.Std.sigD16.etrg k)} → {w' : Heap 𝔸} →
    Res.mk B (b, w') ∈ O → B ⊆ supp (b, w') → w'.dom ⊆ w.dom ∪ B :=
  proof_step_ownAct

theorem mt_ownAct (a : (model 𝔸).sig.Act) (w : Heap 𝔸) (B : Finset 𝔸) (b : (model 𝔸).sig.Ret a.kind)
    (w' : Heap 𝔸) (hs : (model 𝔸).Mt.ActStep a w B b w') : w'.dom ⊆ w.dom ∪ B :=
  proof_mt_ownAct a w B b w' hs

theorem backHyp_std {Y : Type} [Nominal 𝔸 Y]
    {E : Pool.Env 𝔸 (Heap 𝔸) (thr 𝔸).Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {G : Finset 𝔸}
    (hN : E.Named G) :
    Pool.BackHyp (model 𝔸).Mt (thr 𝔸).sem E Heap.dom G :=
  proof_backHyp_std hN

theorem pEHyp_std : Pool.PEHyp (model 𝔸).Mt (thr 𝔸).sem Heap.dom :=
  proof_pEHyp_std

theorem fwdHyp_std {Y Z Zr : Type} [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]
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
    Pool.FwdHyp (model 𝔸).Mt (thr 𝔸).sem E Heap.dom G Rs F τz d Jr :=
  proof_fwdHyp_std hN htight hfEq htEq hdEq hjEq hres

end

end SSA.V76b54c82.SC.Std
