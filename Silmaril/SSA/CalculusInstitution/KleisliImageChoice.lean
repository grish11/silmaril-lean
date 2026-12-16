module

public import Silmaril.SSA.CalculusInstitution.KleisliImageAdjunction

/-!
# Independence of the choice of generic computations

The unique change of representing objects intertwining the encodings
is an isomorphism of monads. It respects strength and any given
Elgot iteration.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage.Representation

open CategoryTheory MonoidalCategory
open _root_.SSA (IndexedFreyd IndexedElgotFreyd Distributive)
open scoped _root_.SSA

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedFreyd.{w} V} (r s t : Representation K) {Δ A B : V}

def change (A : V) : r.obj A ⟶ s.obj A := s.encode (r.generic A)

theorem encode_change (f : K.Hom Δ A) : r.encode f ≫ r.change s A = s.encode f := by
  rw [change, ← s.encode_reidx, r.generic_reidx]

theorem change_unique (g : r.obj A ⟶ s.obj A)
    (h : ∀ {Γ} (f : K.Hom Γ A), r.encode f ≫ g = s.encode f) : g = r.change s A := by
  simpa only [change, encode_generic, Category.id_comp] using h (r.generic A)

@[simp] theorem change_self (A : V) : r.change r A = 𝟙 _ := r.encode_generic A

theorem change_comp (A : V) : r.change s A ≫ s.change t A = r.change t A :=
  s.encode_change t (r.generic A)

theorem change_extend (f : A ⟶ r.obj B) :
    r.extend f ≫ r.change s B = r.change s A ≫ s.extend (f ≫ r.change s B) := by
  have h := r.encode_change s (r.decode f)
  rw [r.encode_decode] at h
  rw [h, extend, r.encode_change, s.encode_comp]; rfl

/-- The same comparison is natural even along effectful arrows. -/
theorem change_natural {X Y : Effects K} (f : X ⟶ Y) :
    r.rightAdjoint.map f ≫ r.change s Y = r.change s X ≫ s.rightAdjoint.map f := by
  erw [rightAdjoint_map, rightAdjoint_map, change_extend, encode_change]

/-- Compatibility with extension implies naturality and compatibility with
multiplication by the library theorem for Kleisli triple maps. -/
def changeHom : r.monad ⟶ s.monad :=
  Calco2019.KleisliTriple.Hom.toMonadHom (A := r.triple) (B := s.triple)
    ⟨r.change s, fun A => r.encode_change s (K.pure (𝟙 A)), r.change_extend s⟩

def changeIso : r.monad ≅ s.monad where
  hom := r.changeHom s
  inv := s.changeHom r
  hom_inv_id := MonadHom.ext' _ _ (funext fun A => (r.change_comp s r A).trans (r.change_self A))
  inv_hom_id := MonadHom.ext' _ _ (funext fun A => (s.change_comp r s A).trans (s.change_self A))

theorem changeIso_app (A : V) : (r.changeIso s).hom.app A = r.change s A := rfl

theorem changeIso_unique (i : r.monad ≅ s.monad)
    (h : ∀ {Γ X} (f : K.Hom Γ X), r.encode f ≫ i.hom.app X = s.encode f) :
    i = r.changeIso s :=
  Iso.ext (MonadHom.ext' _ _ (funext fun X => r.change_unique s (i.hom.app X) h))

theorem changeIso_self : r.changeIso r = Iso.refl _ :=
  Iso.ext (MonadHom.ext' _ _ (funext r.change_self))

theorem changeIso_comp : r.changeIso s ≪≫ s.changeIso t = r.changeIso t :=
  Iso.ext (MonadHom.ext' _ _ (funext (r.change_comp s t)))

theorem change_strength (Δ A : V) :
    r.strength Δ A ≫ r.change s (Δ ⊗ A) = Δ ◁ r.change s A ≫ s.strength Δ A :=
  (r.encode_change s (K.act Δ (r.generic A))).trans (s.encode_act Δ (r.generic A))

variable {E : IndexedElgotFreyd.{w} V} (p q : Representation E.toIndexedFreyd)

theorem change_dagger (f : A ⟶ p.obj (B ⊕ₒ A)) :
    p.dagger f ≫ p.change q B = q.dagger (f ≫ p.change q (B ⊕ₒ A)) := by
  have h := p.encode_change q (p.decode f)
  rw [p.encode_decode] at h
  rw [h, ← q.encode_dagger, dagger, p.encode_change]

/-- Open feedback commutes with the change of representatives. -/
theorem change_iter (f : Δ ⊗ A ⟶ p.obj (B ⊕ₒ A)) :
    p.elgot.toIndexedElgotFreyd.iter f ≫ p.change q B =
      q.elgot.toIndexedElgotFreyd.iter (f ≫ p.change q (B ⊕ₒ A)) := by
  have h := p.encode_change q (E.iter (p.decode f))
  erw [p.encode_iter, q.encode_iter, ← p.encode_change q (p.decode f), p.encode_decode] at h
  exact h

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage.Representation
