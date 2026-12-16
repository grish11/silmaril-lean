module

public import Silmaril.SSA.AssertionPowerset.Strong.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Proofs

open CategoryTheory MonoidalCategory SSA.Distributive

universe u
variable {H X Y Z D : Type u}

theorem dagger_natural (f : X → Beh H (Y ⊕ X)) (g : Y → Beh H Z) (x : X) :
    seq (dagger f x) g = dagger (fun a => seq (f a)
      (Sum.elim (fun y => seq (g y) (fun z => ret (.inl z))) (fun b => ret (.inr b)))) x := by
  have e := congrFun ((contMonad H).iter_bind
    (fun p : PUnit × X => f p.2) (fun p : PUnit × Y => g p.2)) (PUnit.unit, x)
  unfold SSA.ContMonad.bindK at e
  rw [iter_eq_dagger, iter_eq_dagger] at e
  exact e

theorem dagger_codiag (f : X → Beh H ((Y ⊕ X) ⊕ X)) (x : X) :
    dagger (fun a => seq (f a) (fun z => ret (Sum.elim id Sum.inr z))) x =
      dagger (dagger f) x := by
  have e := congrFun ((contMonad H).iter_codiag (fun p : PUnit × X => f p.2)) (PUnit.unit, x)
  simp only [iter_eq_dagger] at e
  exact e.symm

theorem dagger_uniform (f : X → Beh H (Y ⊕ X)) (g : Z → Beh H (Y ⊕ Z)) (j : X → Z)
    (h : ∀ x, seq (f x) (Sum.elim (fun y => ret (.inl y)) (fun a => ret (.inr (j a)))) =
      g (j x)) (x : X) : dagger f x = dagger g (j x) := by
  have e := congrFun ((contMonad H).iter_unif
    (fun p : PUnit × X => j p.2) (fun p => f p.2) (fun p => g p.2)
    (funext fun p => h p.2)) (PUnit.unit, x)
  simpa only [iter_eq_dagger] using e

theorem dagger_strength (f : X → Beh H (Y ⊕ X)) (d : D) (x : X) :
    seq (dagger f x) (fun y => ret (d, y)) =
      dagger (fun p : D × X => seq (f p.2)
        (Sum.elim (fun y => ret (.inl (p.1, y))) (fun a => ret (.inr (p.1, a))))) (d, x) := by
  rw [dagger_natural]
  apply dagger_uniform _ _ (fun a => (d, a)) _ x
  intro a
  rw [seq_assoc]
  apply congrArg (seq (f a))
  funext z
  cases z <;> simp [ret_seq]

theorem ext_seq (k : X ⟶ Beh H Y) (c : Beh H X) :
    (strongMonad H).ext k c = seq c (fun x => k x) := by
  change seq (seq c (fun x => ret (k x))) id = _
  simp only [seq_assoc, ret_seq, id_eq]

theorem cat_fix (f : X ⟶ Beh H (Y ⊕ X)) :
    ↾(dagger (fun x => f x)) = f ≫ (strongMonad H).ext
      (desc ((strongMonad H).unit Y) (↾(dagger (fun x => f x)))) := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun x => ?_
  rw [types_comp_apply, ext_seq]
  exact dagger_fix (fun z => f z) x

theorem cat_nat (f : X ⟶ Beh H (Y ⊕ X)) (g : Y ⟶ Beh H Z) :
    ↾(dagger (fun x => f x)) ≫ (strongMonad H).ext g =
      ↾(dagger (fun x => (strongMonad H).ext
        (desc (g ≫ (strongMonad H).map (inl Z X)) (inr Z X ≫ (strongMonad H).unit (Z ⊕ X)))
        (f x))) := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun x => ?_
  let k : (Y ⊕ X) ⟶ Beh H (Z ⊕ X) := desc (g ≫ (strongMonad H).map (inl Z X))
    (inr Z X ≫ (strongMonad H).unit (Z ⊕ X))
  change (strongMonad H).ext g (dagger (fun z => f z) x) =
    dagger (fun a => (strongMonad H).ext k (f a)) x
  rw [ext_seq, dagger_natural]
  apply congrArg (fun body => dagger body x)
  funext a
  exact (ext_seq k (f a)).symm

theorem cat_unif (f : X ⟶ Beh H (Y ⊕ X)) (g : Z ⟶ Beh H (Y ⊕ Z)) (j : X ⟶ Z)
    (h : f ≫ (strongMonad H).map (desc (inl Y Z) (j ≫ inr Y Z)) = j ≫ g) :
    ↾(dagger (fun x => f x)) = j ≫ ↾(dagger (fun z => g z)) := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun x => ?_
  apply dagger_uniform (fun x => f x) (fun z => g z) (fun x => j x) _ x
  intro a
  have e := congrArg (fun k : X ⟶ Beh H (Y ⊕ Z) => k a) h
  change seq (f a) (fun z => ret (Sum.elim Sum.inl (fun b => Sum.inr (j b)) z)) = g (j a) at e
  rw [← e]
  apply congrArg (seq (f a))
  funext z
  cases z <;> rfl

theorem cat_strength (D : Type u) (f : X ⟶ Beh H (Y ⊕ X)) :
    D ◁ ↾(dagger (fun x => f x)) ≫ (strongMonad H).str D Y =
      ↾(dagger (fun p : D × X =>
        (D ◁ f ≫ (strongMonad H).str D (Y ⊕ X) ≫ (strongMonad H).map (distl D Y X)) p)) := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun p => ?_
  change seq (dagger (fun x => f x) p.2) (fun y => ret (p.1, y)) =
    dagger (fun q : D × X => seq (seq (f q.2) (fun z => ret (q.1, z)))
      (fun r => ret (distl D Y X r))) p
  rw [dagger_strength]
  simp only [seq_assoc, ret_seq]
  apply congrArg (fun k => dagger k p)
  funext q
  apply congrArg (seq (f q.2))
  funext z
  cases z <;> rfl

end Silmaril.SSA.AssertionPowerset.Proofs
