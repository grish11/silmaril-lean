module

public import Silmaril.Proofs.SSA.BasePreservation.Tightening.Entries

/-! Synchronize two checks of a standard action by identifying their residual heap
and specification argument. Extends Neel Krishnaswami's `ssa-v2`. -/

@[expose] public section

namespace SSA.BasePreservation.Tightening.Proofs
open Ref Nom SSA.Std SepAlg BaseStructure Conservativity.Sequential
open Silmaril.SSA.RestrictiveExits.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {A B : sig.Ty} {μ : Mode}

open scoped ProdAlg

variable {f : sig.EOp}

theorem agree_split (a : (model N).ty (sig.esrc f))
    {g g' : (model N).ty ((specs N).sp f).G} {w d w' d' h : Heap N}
    (p : w ∈ ((specs N).sp f).pre a g) (q : w' ∈ ((specs N).sp f).pre a g')
    (j : Join w d h) (j' : Join w' d' h) : g = g' ∧ d = d' := by
  cases f
  case read =>
    change w = Heap.single a g at p
    change w' = Heap.single a g' at q
    obtain rfl := p
    obtain rfl := q
    have l := of_join_single (join_comm j)
    have r := of_join_single (join_comm j')
    exact ⟨Option.some.inj (l.1.symm.trans r.1), l.2.2.2.trans r.2.2.2.symm⟩
  all_goals refine ⟨rfl, ?_⟩
  case alloc | ch =>
    change w = emp at p
    change w' = emp at q
    rw [p] at j
    rw [q] at j'
    exact join_cancel (join_comm j) (join_comm j')
  case write | free =>
    obtain ⟨v, rfl⟩ := p
    obtain ⟨v', rfl⟩ := q
    exact (of_join_single (join_comm j)).2.2.2.trans (of_join_single (join_comm j')).2.2.2.symm

variable (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ ((specs N).sp f).G)
  (F : Assn (model N) Γ) (C : Assn (model N) (sig.etrg f :: Γ))

/-- Remember the backward check's exclusion witness beside the original frame. -/
private noncomputable def frame (B : sig.Ty) : Assn (model N) (B :: Γ) :=
  F.wk.and ⟨fun y => residual (specs N) B f ((model N).val v y.1) ((model N).val e y.1)
    y.2 (fun x => C.sat (y.1, x)), fun π y d hd => by
      change π • d ∈ residual (specs N) B f ((model N).val v (π • y.1))
        ((model N).val e (π • y.1)) _ _
      rw [Model.val_smul, Model.val_smul]
      exact residual_smul (C := fun x => C.sat (y.1, x)) (D := fun x => C.sat (π • y.1, x))
        π (fun x => C.smul_mem π (y.1, x)) hd⟩

private abbrev shift : Subst Γ (B :: Γ) := Subst.ofRen Ren.wk

private theorem val_shift {D : sig.Ty} (u : Tm sig .pure Γ D) (γ : (model N).env Γ)
    (z : (model N).ty B) : (model N).val (u.subst shift) (γ, z) = (model N).val u γ := by
  rw [Model.val_subst, show shift = Subst.wk from rfl, Model.substEnv_wk]

variable {L : LTyR (model N) Γ l} {r : RTm (model N) (sig.etrg f :: Γ) l .reg}
  {P : Assn (model N) Γ} {U : Assn (model N) (sig.etrg f :: Γ)}

theorem synchronize (hr : Core (.reg μ L.wk r U Fx.none))
    (feed : ∀ δ h, h ∈ ((((specs N).sp f).postAt v e).star F.wk).sat δ →
      ((specs N).fresh f → h ∈ (Assn.fresh (I := model N)).sat δ) → h ∈ C.sat δ → h ∈ U.sat δ)
    (old : P.Entails ((((specs N).sp f).preAt v e).star F))
    (newCheck : ∀ γ, P.sat γ ⊆ action (specs N) B f ((model N).val v γ) (fun x => C.sat (γ, x))) :
    Core (.reg μ L (.op f v r) P Fx.none) := by
  let σ := shift (Γ := Γ) (B := B)
  let D := frame v e F C B
  let pre := (((specs N).sp f).preAt (v.subst σ) (e.subst σ)).star D
  let post := (((specs N).sp f).postAt (v.subst σ) (e.subst σ)).star D.wk
  have before : P.Entails pre.ex := by
    intro γ h hh
    obtain ⟨w, d, hw, hd, hj⟩ := old γ hh
    obtain ⟨g, z, w', d', hw', hd', hj'⟩ := newCheck γ hh
    obtain ⟨rfl, rfl⟩ := agree_split ((model N).val v γ) hw hw' hj hj'
    refine ⟨z, w, d, ?_, ⟨hd, hd'⟩, hj⟩
    change w ∈ ((specs N).sp f).pre ((model N).val (v.subst σ) (γ, z)) ((model N).val (e.subst σ) (γ, z))
    rw [val_shift, val_shift]
    exact hw
  have after (δ : (model N).env (sig.etrg f :: B :: Γ)) (h : Heap N)
      (hh : h ∈ post.sat δ) (hf : (specs N).fresh f → h ∈ (Assn.fresh (I := model N)).sat δ) :
      h ∈ (U.substS σ.lift).sat δ := by
    rcases δ with ⟨⟨γ, z⟩, x⟩
    obtain ⟨w, d, hw, ⟨hd, res⟩, j⟩ := hh
    change w ∈ ((specs N).sp f).post ((model N).val (v.subst σ) (γ, z)) ((model N).val (e.subst σ) (γ, z)) x at hw
    rw [val_shift, val_shift] at hw
    change h ∈ U.sat ((model N).substEnv σ.lift ((γ, z), x))
    rw [Model.substEnv_lift, show σ = Subst.wk from rfl, Model.substEnv_wk]
    have hs (fr : (specs N).fresh f) : Disjoint (supp (𝔸 := N) x) (supp γ ∪ supp z) := by
      rw [← supp_prod]
      exact hf fr
    exact feed _ _ ⟨w, d, hw, hd, j⟩ (fun fr => (hs fr).mono_right Finset.subset_union_left)
      (res x (fun fr => (hs fr).mono_right Finset.subset_union_right) w hw h j)
  have h := on_subst (heapSubst N) (by decide) (fun _ => by decide) hr σ.lift (fun bad => (bad.2 rfl).elim)
  have shiftL : L.substS σ = L.wk := by rw [show σ = Subst.ofRen Ren.wk from rfl, LTyR.substS_ofRen, LTyR.wk_eq_ren]
  simp only [BaseStructure.subst, LTyR.substS_wk, shiftL] at h
  have hu : Core (.reg μ L.wk ((RTm.op f v r).wk) pre Fx.none) := by
    rw [wk_eq_subst]
    by_cases fr : (specs N).fresh f
    · exact .subEffectReg (by decide) (.opFresh (ε := Fx.none) (by decide) _ _ fr
        (.conseq (by decide) h fun δ a hh => after δ a hh.1 fun _ => hh.2)) (Fx.le_none _)
    · exact .subEffectReg (by decide) (.op (ε := Fx.none) (by decide) _ _
        (.conseq (by decide) h fun δ a hh => after δ a hh fun bad => (fr bad).elim)) (Fx.le_none _)
  exact .conseq (by decide) (.exReg (by decide) hu) before

end SSA.BasePreservation.Tightening.Proofs
