module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Patterns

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

end Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict
