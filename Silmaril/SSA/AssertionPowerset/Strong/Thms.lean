module

public import Silmaril.SSA.AssertionPowerset.Strong.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Strong.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

open CategoryTheory MonoidalCategory SSA.Distributive

universe u
variable {H X Y Z D : Type u}

theorem ext_seq (k : X ⟶ Beh H Y) (c : Beh H X) :
    (strongMonad H).ext k c = seq c (fun x => k x) :=
  Proofs.ext_seq k c

theorem dagger_natural (f : X → Beh H (Y ⊕ X)) (g : Y → Beh H Z) (x : X) :
    seq (dagger f x) g = dagger (fun a => seq (f a)
      (Sum.elim (fun y => seq (g y) (fun z => ret (.inl z))) (fun b => ret (.inr b)))) x :=
  Proofs.dagger_natural f g x

theorem dagger_codiag (f : X → Beh H ((Y ⊕ X) ⊕ X)) (x : X) :
    dagger (fun a => seq (f a) (fun z => ret (Sum.elim id Sum.inr z))) x =
      dagger (dagger f) x :=
  Proofs.dagger_codiag f x

theorem dagger_uniform (f : X → Beh H (Y ⊕ X)) (g : Z → Beh H (Y ⊕ Z)) (j : X → Z)
    (h : ∀ x, seq (f x) (Sum.elim (fun y => ret (.inl y)) (fun a => ret (.inr (j a)))) =
      g (j x)) (x : X) : dagger f x = dagger g (j x) :=
  Proofs.dagger_uniform f g j h x

theorem dagger_strength (f : X → Beh H (Y ⊕ X)) (d : D) (x : X) :
    seq (dagger f x) (fun y => ret (d, y)) =
      dagger (fun p : D × X => seq (f p.2)
        (Sum.elim (fun y => ret (.inl (p.1, y))) (fun a => ret (.inr (p.1, a))))) (d, x) :=
  Proofs.dagger_strength f d x

/-- M1–M2 with the strong Elgot axioms of Krishnaswami's Definition 1.8. -/
noncomputable def strongElgot (H : Type u) : SSA.StrongElgotMonad (Type u) where
  toStrongMonad := strongMonad H
  dagger f := ↾(dagger (fun x => f x))
  fixpoint f := by exact Proofs.cat_fix f
  naturality f g := by exact Proofs.cat_nat f g
  codiagonal f := ConcreteCategory.hom_ext (C := Type u) _ _ fun x =>
    dagger_codiag (fun z => f z) x
  uniformity f g j h := by exact Proofs.cat_unif f g j h
  strength D {_ _} f := by exact Proofs.cat_strength D f

end Silmaril.SSA.AssertionPowerset
