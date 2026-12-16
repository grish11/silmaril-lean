module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Substitution
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.Tuples

/-! # Tuple β, η and lookup in both normal forms -/

public section

namespace SSA.Indexed

variable {S : Sig} {d : Dialect} {Γ Ξ L : Ctx S} {A : S.Ty} {n : Nat}

namespace NormalTree

@[simp] theorem fill_old (σ : Subst Γ Ξ) (X : Fin n → S.Ty)
    (v : ∀ i, Tm S .pure Ξ (X i)) (z : Var Γ A) :
    fill σ X v (SSA.Ord.Var.extL z) = σ z :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.fill_old σ X v z

@[simp] theorem fill_field (σ : Subst Γ Ξ) (X : Fin n → S.Ty)
    (v : ∀ i, Tm S .pure Ξ (X i)) (i : Fin n) :
    fill σ X v (field X i) = v i :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.fill_field σ X v i

theorem pattern_tuple (X : Fin n → S.Ty) (v : ∀ i, Tm S .pure Γ (X i))
    (k : Rgn S (SSA.Ord.ext Γ (bindings X)) L) :
    Rgn.Eqv (pattern X (Iter.tuple X v) k) (k.subst (fill (Subst.id Γ) X v)) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.pattern_tuple X v k

end NormalTree

variable (f g : Form d n) (X : Fin n → S.Ty) (v : ∀ i, Atom d S Γ (X i))

theorem AnfTree.unpack_tuple (t : AnfTree d S (SSA.Ord.ext Γ (bindings X)) L) :
    Rgn.Eqv (unpack f X (.tuple g X v) t).rgn
      (t.rgn.subst (NormalTree.fill (Subst.id Γ) X (fun i => (v i).expand.tm))) := by
  rw [unpack_rgn, Atom.expand, Ord.tuple_tm]
  exact NormalTree.pattern_tuple X _ _

theorem StrictTree.unpack_tuple (t : StrictTree d S (SSA.Ord.ext Γ (bindings X)) L) :
    Rgn.Eqv (unpack f X (.tuple g X v) t).rgn
      (t.rgn.subst (NormalTree.fill (Subst.id Γ) X (fun i => (v i).expand.tm))) := by
  rw [unpack_rgn, Atom.expand, Ord.tuple_tm]
  exact NormalTree.pattern_tuple X _ _

theorem NormalTree.repack_fill (σ : Subst Γ Ξ) (x : ∀ i, Tm S .pure Ξ (X i)) :
    (AtomSubst.repack f X).toSubst.comp (fill σ X x) = σ.cons (Iter.tuple X x) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.repack_fill f X σ x

theorem NormalTree.pattern_eta (z : Tm S .pure Γ (product.fold X)) (k : Rgn S (product.fold X :: Γ) L) :
    Rgn.Eqv (pattern X z (k.subst (AtomSubst.repack f X).toSubst)) (k.subst₁ z) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.pattern_eta f X z k

theorem AnfTree.unpack_eta (z : Atom d S Γ (product.fold X))
    (k : AnfTree d S (product.fold X :: Γ) L) :
    Rgn.Eqv (unpack f X z (k.subst (AtomSubst.repack g X))).rgn (k.rgn.subst₁ z.expand.tm) := by
  rw [unpack_rgn, subst_rgn]
  exact NormalTree.pattern_eta g X _ _

theorem StrictTree.unpack_eta (z : Atom d S Γ (product.fold X))
    (k : StrictTree d S (product.fold X :: Γ) L) :
    Rgn.Eqv (unpack f X z (k.subst (AtomSubst.repack g X))).rgn (k.rgn.subst₁ z.expand.tm) := by
  rw [unpack_rgn, subst_rgn]
  exact NormalTree.pattern_eta g X _ _

end SSA.Indexed
