module

public import Silmaril.SSA.CalculusInstitution.KleisliImageModels
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The right adjoint of the pure functor

Use Neel Krishnaswami's ordinary composition on indexed Freyd
computations. This new adjunction starts with an arbitrary Freyd
category over the value category. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory
open _root_.SSA (IndexedFreyd Sig Distributive)

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (K : IndexedFreyd.{w} V)

/-- The same objects with Krishnaswami's computation arrows. -/
@[implicit_reducible] def Effects (_K : IndexedFreyd.{w} V) := V

instance : Category.{w} (Effects K) where
  Hom := K.Hom
  id A := K.pure (@CategoryStruct.id V _ A)
  comp := K.comp
  id_comp := K.id_comp'
  comp_id := K.comp_id'
  assoc := K.comp_assoc

/-- The identity-on-objects functor of pure maps. Faithfulness is unnecessary. -/
@[implicit_reducible] def J : V ⥤ Effects K where
  obj A := A
  map := K.pure
  map_id _ := rfl
  map_comp f g := K.pure_comp_pure f g

variable {K}

def ofAdjunction {U : Effects K ⥤ V} (a : J K ⊣ U) : Representation K where
  obj A := U.obj A
  repr A := {
    homEquiv := (a.homEquiv _ A).symm
    homEquiv_comp f g := by
      exact (a.homEquiv_naturality_left_symm f g).trans (K.pure_comp _ _) }

namespace Representation

variable (r : Representation K)

def transpose (Δ : V) (A : Effects K) : ((J K).obj Δ ⟶ A) ≃ (Δ ⟶ r.obj A) :=
  (r.repr A).homEquiv.symm

theorem transpose_natural (Δ' Δ : V) (A : Effects K)
    (f : Δ' ⟶ Δ) (g : (J K).obj Δ ⟶ A) :
    r.transpose Δ' A ((J K).map f ≫ g) = f ≫ r.transpose Δ A g :=
  r.encode_before f g

@[implicit_reducible] def rightAdjoint : Effects K ⥤ V :=
  Adjunction.rightAdjointOfEquiv r.transpose r.transpose_natural

def adjunction : J K ⊣ r.rightAdjoint :=
  Adjunction.adjunctionOfEquivRight r.transpose r.transpose_natural

theorem homEquiv_eq (Δ : V) (A : Effects K) :
    r.adjunction.homEquiv Δ A = r.transpose Δ A := by
  unfold adjunction Adjunction.adjunctionOfEquivRight
  rw [Adjunction.mkOfHomEquiv_homEquiv]

theorem unit_eq (A : V) : r.adjunction.unit.app A = r.unit A := rfl

theorem counit_eq (A : Effects K) : r.adjunction.counit.app A = r.generic A := rfl

theorem rightAdjoint_map {A B : Effects K} (f : A ⟶ B) :
    r.rightAdjoint.map f = r.extend (r.encode f) := by
  change r.encode (K.comp (r.generic _) f) = _
  rw [r.encode_comp, r.encode_generic, Category.id_comp]

theorem monad_map {A B : V} (f : A ⟶ B) :
    r.adjunction.toMonad.map f = r.monad.map f := by
  change r.encode (K.comp (r.generic _) (K.pure f)) = _
  erw [r.encode_after, r.encode_generic, Category.id_comp]

theorem monad_mul (A : V) : r.adjunction.toMonad.μ.app A = r.monad.μ.app A := rfl

/-- The canonical comparison is the identity at every object. -/
def adjunctionMonadIso : r.adjunction.toMonad ≅ r.monad :=
  MonadIso.mk
    (NatIso.ofComponents (fun A => Iso.refl (r.obj A))
      (fun f => (Category.comp_id _).trans ((r.monad_map f).trans (Category.id_comp _).symm)))
    (fun _ => Category.comp_id _)
    (by intro X
        change _ ≫ 𝟙 _ = (r.adjunction.toMonad.map (𝟙 _) ≫ 𝟙 _) ≫ _
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.id_comp]; rfl)

theorem adjunctionMonadIso_app (A : V) : r.adjunctionMonadIso.hom.app A = 𝟙 (r.obj A) := rfl

end Representation

theorem isLeftAdjoint_iff : (J K).IsLeftAdjoint ↔ Representable K :=
  ⟨fun ⟨_, ⟨a⟩⟩ => (ofAdjunction a).representable, fun h => h.choose.adjunction.isLeftAdjoint⟩

/-- Iteration imposes no further existence condition on the adjunction. -/
theorem essImage_iff_leftAdjoint {S : Sig} (I : Categorical V S) :
    (embed V S).essImage I ↔ (J I.bg.toIndexedFreyd).IsLeftAdjoint :=
  (essImage_iff I).trans isLeftAdjoint_iff.symm

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
