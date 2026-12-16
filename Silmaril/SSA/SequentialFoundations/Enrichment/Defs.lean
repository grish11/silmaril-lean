module

public import Silmaril.SSA.SequentialFoundations.Fibre.Thms
public import Silmaril.SSA.Krishnaswami.Cat.KForm.Thms
public import Silmaril.SSA.StrongIndexed.Adjunction
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Generalized elements of an EEC† model

New Silmaril constructions for Neel Krishnaswami, *ssa-v2*,
notes/proofs.md §§8.1–8.3, 8.6. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace SSA.SequentialFoundations

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  (M : Model V)

/-- Evaluate contextual composition on the universal pair of arrows. -/
def homComp (P Q R : M.Obj) : M.hom P Q ⊗ M.hom Q R ⟶ M.hom P R :=
  M.comp (fst _ _) (snd _ _)

/-- The computation category with arrows parametrized by Γ. -/
structure Context (Γ : V) where
  val : M.Obj

instance (Γ : V) : Category.{v} (Context M Γ) where
  Hom P Q := Γ ⟶ M.hom P.val Q.val
  id P := toUnit Γ ≫ M.id P.val
  comp := M.comp
  id_comp := M.id_comp
  comp_id := M.comp_id
  assoc := M.assoc

/-- Precomposition in the value category leaves computation objects unchanged. -/
def pull {Γ Δ : V} (u : Δ ⟶ Γ) : Context M Γ ⥤ Context M Δ where
  obj P := ⟨P.val⟩
  map {P Q} f := (show Δ ⟶ M.hom P.val Q.val from u ≫ f)
  map_id P := comp_toUnit_assoc u (M.id P.val)
  map_comp f g := M.reidx_comp u f g

end SSA.SequentialFoundations
