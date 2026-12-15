module

public import Silmaril.Prelude.TypeFamily.Bundles
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Types.Basic

/-! # Mathlib categories of bundled fixed representations -/

@[expose] public section
namespace Silmaril.TypeFamily

open CategoryTheory CategoryTheory.Limits

universe u a b
variable {P : Type a} {Q : Type b}

instance : Category (Bundle.{u} P) where
  Hom := Bundle.Hom
  id := Bundle.Hom.id
  comp f g := g.comp f
  id_comp := Bundle.Hom.comp_id
  comp_id := Bundle.Hom.id_comp
  assoc f g h := (Bundle.Hom.assoc h g f).symm

def Bundle.restrictFunctor (r : Q → P) : Bundle.{u} P ⥤ Bundle.{u} Q where
  obj X := X.restrict r
  map f := Bundle.Hom.restrict f r
  map_id _ := Bundle.Hom.restrict_id r
  map_comp f g := Bundle.Hom.restrict_comp r g f

def Bundle.forget (P : Type a) : Bundle.{u} P ⥤ Type u where
  obj := Bundle.El
  map f := TypeCat.ofHom (Bundle.Hom.map f)
  map_id _ := rfl
  map_comp _ _ := rfl

def Both.defaultFunctor (P : Type a) : Both.{u} P ⥤ Default.{u} :=
  Bundle.restrictFunctor (fun _ => none)

def Both.abisFunctor (P : Type a) : Both.{u} P ⥤ Bundle.{u} P :=
  Bundle.restrictFunctor some

def Bundle.isInitial (P : Type a) : IsInitial (Bundle.initial.{u} P) :=
  IsInitial.ofUniqueHom Bundle.fromInitial Bundle.initial_unique

instance : HasInitial (Bundle.{u} P) := (Bundle.isInitial P).hasInitial

instance : Category (Chosen.{u} P) where
  Hom := Chosen.Hom
  id X := Bundle.Hom.id X.both
  comp f g := Bundle.Hom.comp g f
  id_comp f := Bundle.Hom.comp_id f
  comp_id f := Bundle.Hom.id_comp f
  assoc f g h := (Bundle.Hom.assoc h g f).symm

def Chosen.bothFunctor (P : Type a) : Chosen.{u} P ⥤ Both.{u} P where
  obj := Chosen.both
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def Chosen.isInitial (p : P) : IsInitial (Chosen.initial.{u} p) :=
  IsInitial.ofUniqueHom (Chosen.fromInitial p) (Chosen.initial_unique p)

instance [Nonempty P] : HasInitial (Chosen.{u} P) :=
  Nonempty.elim (inferInstance : Nonempty P) fun p => (Chosen.isInitial p).hasInitial

example : HasInitial (Default.{u}) := inferInstance
example : HasInitial (Both.{u} P) := inferInstance
example [Nonempty P] : HasInitial (Chosen.{u} P) := inferInstance

example (X : Chosen.{u} P) :
    ((Chosen.bothFunctor P) ⋙ (Both.abisFunctor P)).obj X = X.toBundle := X.abis_eq

end Silmaril.TypeFamily
