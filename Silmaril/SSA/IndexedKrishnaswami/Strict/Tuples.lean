module

public import Silmaril.SSA.IndexedKrishnaswami.Strict.Interpretation
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Strict.Tuples

/-! # Tuple β and lookup in both normal forms -/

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

end SSA.Indexed
