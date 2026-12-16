module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Patterns

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict

open _root_.SSA SSA.Indexed SSA.Indexed.NormalTree
open SSA.Ord (ARgn SRgn Val)

variable {S : Sig} {Γ L : Ctx S} {d : Dialect}

private theorem arms_rgn {a b : S.Ty} (l : ARgn S (a :: Γ) L) (r : ARgn S (b :: Γ) L) :
    (NormalTree.arms l r).rgn = Lex.arms l.rgn r.rgn := by
  simp only [NormalTree.arms, ARgn.rgn, ARgn.rgn_ren, Val.tm, Lex.arms]

private theorem tail_rgn : ∀ {n} (X : Fin n → S.Ty) (k : ∀ i, ARgn S (X i :: Γ) L),
    (sum.pack (P := fun a => ARgn S (a :: Γ) L) impossible NormalTree.arms X k).rgn =
      sum.pack (P := fun a => Rgn S (a :: Γ) L) (Rgn.abort (.var .z)) Lex.arms X (fun i => (k i).rgn)
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, X, k => (arms_rgn _ _).trans
      (congrArg _ (tail_rgn (fun i => X i.succ) (fun i => k i.succ)))

theorem cases_rgn : ∀ {n} (X : Fin n → S.Ty) (v : Val S Γ (sum.fold X))
    (k : ∀ i, ARgn S (X i :: Γ) L),
    (NormalTree.cases X v k).rgn = Lex.cases X v.tm (fun i => (k i).rgn)
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | _ + 2, X, v, k => congrArg (Rgn.case v.tm (k 0).rgn)
      (tail_rgn (fun i => X i.succ) (fun i => k i.succ))

theorem unpack_rgn {B : Ctx S → Ctx S → Type}
    (one : ∀ {Δ A}, Val S Δ A → B (A :: Δ) L → B Δ L)
    (pair : ∀ {Δ A C}, Val S Δ (.prod A C) → B (C :: A :: Δ) L → B Δ L)
    (rgn : ∀ {Δ}, B Δ L → Rgn S Δ L)
    (h₁ : ∀ {Δ A} (v : Val S Δ A) k, rgn (one v k) = .let_ v.tm (rgn k))
    (h₂ : ∀ {Δ A C} (v : Val S Δ (.prod A C)) k, rgn (pair v k) = .letpair v.tm (rgn k)) :
    ∀ {Γ n} (X : Fin n → S.Ty) (v : Val S Γ (Indexed.product.fold X)) (k : B (SSA.Ord.ext Γ (bindings X)) L),
      rgn (unpack one pair X v k) = pattern X v.tm (rgn k)
  | _, 0, _, v, k => h₁ v k
  | _, 1, _, v, k => h₁ v k
  | _, 2, _, v, k => h₂ v k
  | _, _ + 3, X, v, k => (h₂ v _).trans (congrArg (Rgn.letpair v.tm)
      (unpack_rgn one pair rgn h₁ h₂ (fun i => X i.succ) (.var .z) k))

theorem pattern_expand : ∀ {Γ n} (X : Fin n → S.Ty) (v : Expr d S .pure Γ (Indexed.product.fold X))
    (t : Region d S (SSA.Ord.ext Γ (bindings X)) L),
    (Region.unpack X v t).expand = pattern X v.expand t.expand
  | _, 0, _, _, _ => rfl
  | _, 1, _, _, _ => rfl
  | _, 2, _, _, _ => rfl
  | _, _ + 3, X, v, t => congrArg (Rgn.letpair v.expand)
      (pattern_expand (fun i => X i.succ) (.var .z) t)

end Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict
