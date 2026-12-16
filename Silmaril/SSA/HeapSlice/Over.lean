module

public import Silmaril.SSA.HeapSlice.Limits
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Comparison with Mathlib's slice of nominal sets (§2.1) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

scoped instance (A : Type) : Nominal A Unit := .discrete A Unit

/-- Over the singleton every footprint and footprint law is unique.
Objects are nominal sets and maps are equivariant functions. -/
abbrev NomSet (A : Type) := Family A Unit

@[implicit_reducible] def nominalSet (A B : Type) [Nominal A B] : NomSet A where
  carrier := B
  fp _ := ()
  fp_smul _ _ := rfl

variable (A W : Type) [Nominal A W]

@[implicit_reducible] def forget : Family A W ⥤ NomSet A where
  obj X := nominalSet A X.carrier
  map f := ⟨f, Hom.map_smul f, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget A W).Faithful where
  map_injective h := Hom.ext fun x => congr_apply h x

/-- Bundle the footprint as an arrow of nominal sets. -/
@[implicit_reducible] def toOver : Family A W ⥤ Over (nominalSet A W) where
  obj X := Over.mk ((forget A W).map (footprint X))
  map f := Over.homMk ((forget A W).map f) (Hom.ext (Hom.map_fp f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Read off the nominal action and footprint of a slice object. -/
@[implicit_reducible] def fromOver : Over (nominalSet A W) ⥤ Family A W where
  obj X := { carrier := X.left.carrier, fp := X.hom, fp_smul := Hom.map_smul X.hom }
  map f := ⟨f.left, Hom.map_smul f.left, congr_apply (Over.w f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A category equivalence with the ordinary slice over the nominal resource set. -/
def overEquivalence : Family A W ≌ Over (nominalSet A W) where
  functor := toOver A W
  inverse := fromOver A W
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := rfl

end Silmaril.SSA.HeapSlice
