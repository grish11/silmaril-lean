module

public import Silmaril.SSA.CalculusInstitution.KleisliImageStrength
import Silmaril.Proofs.SSA.CalculusInstitution.KleisliImageElgot

/-! # The represented monad recovers the given parameterized iteration -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory MonoidalCategory
open _root_.SSA (IndexedElgotFreyd Distributive StrongElgotMonad)
open scoped _root_.SSA

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {E : IndexedElgotFreyd.{w} V} (r : Representation E.toIndexedFreyd)

namespace Representation

@[implicit_reducible] def elgot : StrongElgotMonad V where
  toStrongMonad := r.strong
  dagger := r.dagger
  fixpoint := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.fixpoint r
  naturality := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.naturality r
  codiagonal := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.codiagonal r
  uniformity := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.uniformity r
  strength Δ _ _ f := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.dagger_strength r Δ f

/-- The forward map is the original representation, even on open loop bodies. -/
theorem encode_iter {Δ A B : V} (g : E.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    r.encode (E.iter g) = r.elgot.toIndexedElgotFreyd.iter (r.encode g) := by
  rw [E.iter_eq_dagger, r.encode_dagger, r.encode_bind, r.encode_pure]
  rfl

end Representation

/-- Intrinsic criterion for an iteration-preserving Kleisli presentation. -/
theorem elgot_iff (E : IndexedElgotFreyd.{w} V) :
    (∃ (T : StrongElgotMonad V) (e : E.toIndexedFreyd.Equiv T.toIndexedElgotFreyd.toIndexedFreyd),
      ∀ {Δ A B} (g : E.Hom (Δ ⊗ A) (B ⊕ₒ A)), e.fwd (E.iter g) = T.toIndexedElgotFreyd.iter (e.fwd g)) ↔
    Representable E.toIndexedFreyd :=
  ⟨fun ⟨T, e, _⟩ => ((ofMonad T.toStrongMonad).pull e).representable,
   fun h => ⟨h.choose.elgot, h.choose.equiv, fun g => h.choose.encode_iter g⟩⟩

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
