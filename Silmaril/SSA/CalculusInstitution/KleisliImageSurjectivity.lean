module

public import Silmaril.SSA.CalculusInstitution.KleisliImageLimit

/-!
# When does the Kleisli comparison cover every interpretation?

A new consequence of Neel Krishnaswami's indexed iteration laws and
the stationary sequence construction. Applies to any fixed distributive
value category. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Sig IndexedElgotFreyd Distributive)
open scoped _root_.SSA

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (E : IndexedElgotFreyd.{w} V)

/-- The unconditionally continuing loop supplies a computation at
every profile. No least fixed point semantics is needed. -/
def loop (Δ A : V) : E.Hom Δ A := E.dagger (E.pure (Distributive.inr A Δ))

/-- Thinness of the category of computations, independently of the
pure hom-sets and primitive assignments. -/
def Thin : Prop := ∀ Δ A, Subsingleton (E.Hom Δ A)

/-- In the thin case the terminal value object represents every result. -/
def thinRepresentation (h : Thin E) : Representation E.toIndexedFreyd where
  obj _ := 𝟙_ V
  repr A := {
    homEquiv := {
      toFun := fun _ => loop E _ A
      invFun := fun _ => toUnit _
      left_inv := fun _ => toUnit_unique _ _
      right_inv := fun _ => (h _ _).elim _ _ }
    homEquiv_comp _ _ := (h _ _).elim _ _ }

/-- An exact test for the sequence construction. -/
theorem sequences_representable_iff : Representable (sequences E).toIndexedFreyd ↔ Thin E :=
  ⟨fun h _ A => ⟨fun x y => Classical.byContradiction fun ne => unrepresented E x y ne (h A)⟩,
    fun h => (thinRepresentation (sequences E)
      (fun Δ A => ⟨fun _ _ => Stationary.ext fun _ => (h Δ A).elim _ _⟩)).representable⟩

variable (V) (S : Sig)

/-- Quantification over the entire model groupoid is essential. An
individual non-thin model may well be representable. -/
theorem essSurj_iff :
    (embed V S).EssSurj ↔ ∀ I : Categorical V S, Thin I.bg :=
  ⟨fun h I => (sequences_representable_iff I.bg).mp
    ((essImage_iff _).mp (h.mem_essImage ⟨sequences I.bg, constantInterp I.bg I.interp⟩)),
   fun h => ⟨fun I => (essImage_iff I).mpr (thinRepresentation I.bg (h I)).representable⟩⟩

theorem isEquivalence_iff :
    (embed V S).IsEquivalence ↔ ∀ I : Categorical V S, Thin I.bg :=
  ⟨fun h => (essSurj_iff V S).mp h.essSurj, fun h =>
    ⟨(fullyFaithful V S).faithful, (fullyFaithful V S).full, (essSurj_iff V S).mpr h⟩⟩

/-- A value category with a map from the terminal object to the initial
object is a positive case, regardless of the signature. -/
theorem essSurj_of_unit_to_zero (z : 𝟙_ V ⟶ 𝟘_ V) : (embed V S).EssSurj :=
  (essSurj_iff V S).mpr fun I Δ _ => ⟨I.bg.hom_ext_of_zero (toUnit Δ ≫ z)⟩

variable {V S}

/-- If all models are covered, so are all models of any target of
a signature map. Reduct reflects membership. -/
theorem essSurj_map {T : Sig} (f : SigMap S T) (h : (embed V S).EssSurj) :
    (embed V T).EssSurj :=
  ⟨fun I => (essImage_restrict I f).mp (h.mem_essImage (I.restrict f))⟩

/-- Retain the pure part of a model while replacing each effectful
instruction by the loop in the new background. -/
def loopModel (I : Categorical V S) (K : IndexedElgotFreyd.{v} V) : Categorical V S :=
  ⟨K, ⟨I.interp.base, I.interp.pop, fun _ => loop K _ _⟩⟩

/-- For inhabited model groupoids the answer depends only on the base.
One non-thin background refutes surjectivity at every such signature. -/
theorem essSurj_iff_of_model (I : Categorical V S) :
    (embed V S).EssSurj ↔ ∀ K : IndexedElgotFreyd.{v} V, Thin K :=
  (essSurj_iff V S).trans ⟨fun h K => h (loopModel I K), fun h J => h J.bg⟩

end Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
