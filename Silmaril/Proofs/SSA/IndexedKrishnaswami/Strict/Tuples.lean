module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Subst
public import Silmaril.SSA.IndexedKrishnaswami.Laws

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict

open _root_.SSA SSA.Indexed SSA.Indexed.NormalTree

variable {S : Sig} {Γ Ξ L : Ctx S} {A B : S.Ty}

theorem fill_old {Γ : Ctx S} (σ : Subst Γ Ξ) :
    ∀ {n} (X : Fin n → S.Ty) (v : ∀ i, Tm S .pure Ξ (X i)) (z : Var Γ A),
      fill σ X v (SSA.Ord.Var.extL z) = σ z
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ => rfl
  | _ + 3, X, v, z =>
      fill_old ((σ.cons (v 0)).cons (Iter.tuple (fun i => X i.succ) (fun i => v i.succ)))
        (fun i => X i.succ) (fun i => v i.succ) (.s (.s z))

theorem fill_field {Γ : Ctx S} (σ : Subst Γ Ξ) :
    ∀ {n} (X : Fin n → S.Ty) (v : ∀ i, Tm S .pure Ξ (X i)) (i : Fin n),
      fill σ X v (field X i) = v i
  | 0, _, _, i => Fin.elim0 i
  | 1, _, _, i => Fin.cases rfl (fun j => Fin.elim0 j) i
  | 2, _, _, i => Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  | _ + 3, X, v, i => by
      let Y := fun j => X (Fin.succ j)
      let w := fun j => v (Fin.succ j)
      let τ := (σ.cons (v 0)).cons (Iter.tuple Y w)
      exact Fin.cases (fill_old τ Y w (.s .z)) (fun j => fill_field τ Y w j) i

private theorem one (σ : Subst Γ Ξ) (v : Tm S .pure Γ A) (a : Tm S .pure Ξ A)
    (h : v.subst σ = a) (k : Rgn S (A :: Γ) L) :
    LEqv ((Rgn.let_ v k).tr.subst σ) (k.tr.subst (σ.cons a)) := by
  have e := (Tm.C_pure v k.tr).subst σ
  simpa only [Rgn.tr, LTm.subst₁, LTm.subst_subst, SubstAlg.cons_comp, SubstAlg.id_comp, h] using e

private theorem pair (σ : Subst Γ Ξ) (v : Tm S .pure Γ (.prod A B))
    (a : Tm S .pure Ξ A) (b : Tm S .pure Ξ B) (h : v.subst σ = .pair a b)
    (k : Rgn S (B :: A :: Γ) L) :
    LEqv ((Rgn.letpair v k).tr.subst σ) (k.tr.subst ((σ.cons a).cons b)) := by
  have e := Tm.C_pure v (.letpair (.var .z) (k.tr.ren Ren.wk.lift.lift))
  rw [LTm.letpair_wk_subst₁] at e
  have g := e.subst σ
  rw [LTm.subst, h] at g
  have t := g.trans (.letpair_beta a b _)
  simpa only [Rgn.tr, LTm.subst₂, LTm.subst_subst, Subst.lift_comp_cons, Subst.comp_id] using t

private theorem beta {Γ : Ctx S} (σ : Subst Γ Ξ) :
    ∀ {n} (X : Fin n → S.Ty) (v : Tm S .pure Γ (Indexed.product.fold X))
      (x : ∀ i, Tm S .pure Ξ (X i)), v.subst σ = Iter.tuple X x →
      ∀ k : Rgn S (SSA.Ord.ext Γ (bindings X)) L,
        LEqv ((pattern X v k).tr.subst σ) (k.tr.subst (fill σ X x))
  | 0, _, v, _, hv, k => one σ v .unit hv k
  | 1, _, v, x, hv, k => one σ v (x 0) hv k
  | 2, _, v, x, hv, k => pair σ v (x 0) (x 1) hv k
  | _ + 3, X, v, x, hv, k => by
      let Y := fun j => X (Fin.succ j)
      let w := fun j => x (Fin.succ j)
      let τ := (σ.cons (x 0)).cons (Iter.tuple Y w)
      exact (pair σ v (x 0) (Iter.tuple Y w) hv _).trans
        (beta τ Y (.var .z) w (Tm.up_pure _) k)

theorem pattern_tuple {n : Nat} (X : Fin n → S.Ty) (v : ∀ i, Tm S .pure Γ (X i))
    (k : Rgn S (SSA.Ord.ext Γ (bindings X)) L) :
    Rgn.Eqv (pattern X (Iter.tuple X v) k) (k.subst (fill (Subst.id Γ) X v)) := by
  have h := beta (Subst.id Γ) X (Iter.tuple X v) v (Tm.subst_id _) k
  rw [LTm.subst_id] at h
  exact h.trans (k.tr_subst _).symm

private theorem replace {v w : Tm S .pure Γ A} (h : VEqv v w) (r : Reg S (A :: Γ) (lty L)) :
    LEqv (v.C r) (w.C r) :=
  (Tm.C_pure v r).trans ((LEqv.subst₁_congr r h).trans (Tm.C_pure w r).symm)

private theorem pattern_congr : ∀ {n} (X : Fin n → S.Ty)
    {v w : Tm S .pure Γ (Indexed.product.fold X)}, VEqv v w →
    ∀ k : Rgn S (SSA.Ord.ext Γ (bindings X)) L, Rgn.Eqv (pattern X v k) (pattern X w k)
  | 0, _, _, _, h, _ | 1, _, _, _, h, _ | 2, _, _, _, h, _ | _ + 3, _, _, _, h, _ =>
    replace h _

variable {d : Dialect} {n : Nat}

theorem repack_fill (f : Form d n) (X : Fin n → S.Ty)
    (σ : Subst Γ Ξ) (v : ∀ i, Tm S .pure Ξ (X i)) :
    (AtomSubst.repack f X).toSubst.comp (fill σ X v) = σ.cons (Iter.tuple X v) := by
  funext A x
  cases x <;> simp only [Subst.comp, AtomSubst.toSubst, AtomSubst.repack, Atom.expand,
    Indexed.Ord.tuple_tm, SSA.Ord.Val.tm, Iter.tuple_subst, Tm.subst, Tm.up_pure, Subst.cons,
    fill_field, fill_old]

theorem pattern_eta (f : Form d n) (X : Fin n → S.Ty) (v : Tm S .pure Γ (Indexed.product.fold X))
    (k : Rgn S (Indexed.product.fold X :: Γ) L) :
    Rgn.Eqv (pattern X v (k.subst (AtomSubst.repack f X).toSubst)) (k.subst₁ v) := by
  let x := fun i => Iter.get X i v
  let τ := fill (Subst.id Γ) X x
  let σ := (AtomSubst.repack (Γ := Γ) f X).toSubst
  have h := Iter.tuple_get X v
  refine (pattern_congr X h.symm _).trans ((pattern_tuple X x _).trans ?_)
  have e := ((k.subst σ).tr_subst τ).trans ((k.tr_subst σ).subst τ)
  rw [LTm.subst_subst, show σ.comp τ = (Subst.id Γ).cons (Iter.tuple X x) from repack_fill f X _ x] at e
  exact e.trans ((LEqv.subst₁_congr k.tr h).trans (k.tr_subst₁ v).symm)

end Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict
