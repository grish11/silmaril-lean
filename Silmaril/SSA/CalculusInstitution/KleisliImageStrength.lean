module

public import Silmaril.SSA.CalculusInstitution.KleisliImageDefs
import Silmaril.Proofs.SSA.CalculusInstitution.KleisliImageStrength

/-! # Strength and the indexed comparison for a representable Freyd category -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (IndexedFreyd Distributive StrongMonad)
open scoped _root_.SSA

universe u v w w'
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {K : IndexedFreyd.{w} V} {L : IndexedFreyd.{w'} V}

/-- Pull the representing objects back through a change of effects. -/
def Representation.pull (r : Representation L) (e : K.Equiv L) : Representation K where
  obj := r.obj
  repr A := {
    homEquiv := (r.repr A).homEquiv.trans ⟨e.inv, e.fwd, e.fwd_inv, e.inv_fwd⟩
    homEquiv_comp u f := by
      change e.inv (r.decode (u ≫ f)) = K.reidx u (e.inv (r.decode f))
      apply e.fwd_injective
      rw [e.fwd_reidx, e.fwd_inv, e.fwd_inv]; exact (r.repr A).homEquiv_comp u f }

namespace Representation

variable (r : Representation K) {Δ A B C : V}

/-- Pairing a pure parameter with the generic effect supplies the strength. -/
@[implicit_reducible] def strong : StrongMonad V where
  toMonad := r.monad
  str := r.strength
  str_naturality u f := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.natural r u f
  str_leftUnitor := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.unitor r
  str_associator := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.associator r
  str_eta := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.eta r
  str_mu := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.mu r

theorem ext_eq (f : A ⟶ r.obj B) : r.strong.ext f = r.extend f :=
  r.triple.monad_extend f

theorem encode_bind (f : K.Hom Δ A) (g : K.Hom (Δ ⊗ A) B) :
    r.encode (K.bind f g) = r.strong.bind (r.encode f) (r.encode g) := by
  erw [StrongMonad.bind, r.ext_eq]
  exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.bind r f g

theorem encode_copair (f : K.Hom A C) (g : K.Hom B C) :
    r.encode (K.copair f g) = Distributive.desc (r.encode f) (r.encode g) :=
  Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.copair r f g

/-- The original representing maps themselves preserve all indexed operations. -/
def equiv : K.Equiv r.strong.toIndexedFreyd where
  fwd := r.encode
  inv := r.decode
  inv_fwd := r.decode_encode
  fwd_inv := r.encode_decode
  fwd_reidx := r.encode_reidx
  fwd_pure := r.encode_pure
  fwd_bind := r.encode_bind
  fwd_case := by exact Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage.case r

theorem encode_abort : r.encode (K.abort : K.Hom (Δ ⊗ 𝟘_ V) C) = Distributive.abort :=
  Distributive.abort_ext _ _

end Representation

/-- Even without iteration, representability is necessary and sufficient. -/
theorem strong_iff : (∃ T : StrongMonad V, Nonempty (K.Equiv T.toIndexedFreyd)) ↔ Representable K :=
  ⟨fun ⟨T, ⟨e⟩⟩ => ((ofMonad T).pull e).representable, fun h => ⟨h.choose.strong, ⟨h.choose.equiv⟩⟩⟩

variable {E : _root_.SSA.IndexedElgotFreyd.{w} V} (r : Representation E.toIndexedFreyd) {A B : V}

/-- Transport the ordinary dagger obtained by Krishnaswami at the terminal context. -/
def Representation.dagger (f : A ⟶ r.obj (B ⊕ₒ A)) : A ⟶ r.obj B :=
  r.encode (E.dagger (r.decode f))

theorem Representation.encode_dagger (f : E.Hom A (B ⊕ₒ A)) :
    r.encode (E.dagger f) = r.dagger (r.encode f) := by
  rw [Representation.dagger, r.decode_encode]

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
