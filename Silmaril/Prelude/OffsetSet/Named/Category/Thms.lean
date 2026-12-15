module

public import Silmaril.Prelude.OffsetSet.Named.Category.Defs

/-! # Exact row morphisms and commuting projections -/

@[expose] public section

namespace Silmaril.OffsetSet.Named

open CategoryTheory
open Image (SpecificObj)

variable {L M N : Type}

private theorem map_congr {A B : Type} {f g : A → B} (h : ∀ x, f x = g x) :
    SpecificObj.mapValue (P := fun _ => True) f = SpecificObj.mapValue g :=
  congrArg (SpecificObj.mapValue (P := fun _ => True)) (funext h)

private theorem obj_congr {A B : Type} {f g : A → B} (h : ∀ x, f x = g x) :
    SpecificObj.ofFn B A f (fun _ => True) (fun _ => trivial) = SpecificObj.ofFn B A g _ (fun _ => trivial) :=
  congrArg (fun k => SpecificObj.ofFn B A k (fun _ => True) fun _ => trivial) (funext h)

/-- Rebuilding the graph of a chosen evaluator changes its presentation;
the identity functions identify the old and new objects. -/
def mapIdIso {A : Type} (g : A → A) (e : ∀ x, g x = x) :
    SpecificObj.mapValue g ≅ 𝟭 (SpecificObj A) where
  hom := { app := fun _ => ObjectProperty.homMk ⟨id, fun _ => (e _).symm⟩ }
  inv := { app := fun _ => ObjectProperty.homMk ⟨id, fun _ => e _⟩ }

namespace SetObj

abbrev members (X : SetObj L) := X.obj.value

theorem preserves {X Y : SetObj L} (f : X ⟶ Y) (x) :
    members Y (f.hom.fn x) = members X x := f.hom.respects x

def homMk {X Y : SetObj L} (f : X.obj.carrier → Y.obj.carrier)
    (h : ∀ x, members Y (f x) = members X x) : X ⟶ Y :=
  ObjectProperty.homMk ⟨f, h⟩

theorem forgetLabels_of (H : Type) [HasRows L H] :
    forgetLabels.obj (of H) = OffsetSet.SetObj.of H :=
  obj_congr (erase_rows (H := H))

theorem relabel_comp (f : L → M) (g : M → N) :
    relabel f ⋙ relabel g = relabel (g ∘ f) :=
  map_congr (Named.relabel_comp f g)

theorem relabel_forgetLabels (f : L → M) : relabel f ⋙ forgetLabels = forgetLabels :=
  map_congr (erase_relabel f)

def relabelIdIso : relabel id ≅ 𝟭 (SetObj L) := mapIdIso _ Named.relabel_id

end SetObj

namespace FiniteObj

abbrev members (X : FiniteObj L) := SetObj.members (toSet.obj X)

def fullyFaithfulToSet : (toSet (L := L)).FullyFaithful :=
  SpecificObj.fullyFaithfulMapValue _ fun _ _ h => Finite.ext h

theorem preserves {X Y : FiniteObj L} (f : X ⟶ Y) (x) :
    members Y (f.hom.fn x) = members X x := SetObj.preserves (toSet.map f) x

def homMk {X Y : FiniteObj L} (f : X.obj.carrier → Y.obj.carrier)
    (h : ∀ x, members Y (f x) = members X x) : X ⟶ Y :=
  fullyFaithfulToSet.preimage (SetObj.homMk f h)

theorem toSet_of (H : Type) [HasFiniteRows L H] : toSet.obj (of H) = SetObj.of H :=
  obj_congr (rows_toFinite (H := H))

theorem forgetLabels_of (H : Type) [HasFiniteRows L H] :
    forgetLabels.obj (of H) = OffsetSet.FiniteObj.of H :=
  obj_congr (sorted_toFinite (H := H))

theorem forgetLabels_toSet :
    forgetLabels (L := L) ⋙ OffsetSet.FiniteObj.toSet = toSet ⋙ SetObj.forgetLabels :=
  map_congr Finite.offsets_sorted

theorem relabel_comp (f : L → M) (g : M → N) :
    relabel f ⋙ relabel g = relabel (g ∘ f) :=
  map_congr (Finite.map_comp (rowMap f) (rowMap g))

theorem relabel_toSet (f : L → M) : relabel f ⋙ toSet = toSet ⋙ SetObj.relabel f :=
  map_congr (Finite.members_relabel f)

theorem relabel_forgetLabels (f : L → M) : relabel f ⋙ forgetLabels = forgetLabels :=
  map_congr (Finite.sorted_relabel f)

def relabelIdIso : relabel id ≅ 𝟭 (FiniteObj L) := mapIdIso _ Finite.map_id

end FiniteObj

namespace DisjointObj

abbrev members (X : DisjointObj L) := SetObj.members (toSet.obj X)

def fullyFaithfulToFinite : (toFinite (L := L)).FullyFaithful :=
  SpecificObj.fullyFaithfulMapValue _ fun _ _ h => Disjoint.ext h

def fullyFaithfulToSet : (toSet (L := L)).FullyFaithful :=
  fullyFaithfulToFinite.comp FiniteObj.fullyFaithfulToSet

theorem preserves {X Y : DisjointObj L} (f : X ⟶ Y) (x) :
    members Y (f.hom.fn x) = members X x := SetObj.preserves (toSet.map f) x

def homMk {X Y : DisjointObj L} (f : X.obj.carrier → Y.obj.carrier)
    (h : ∀ x, members Y (f x) = members X x) : X ⟶ Y :=
  fullyFaithfulToSet.preimage (SetObj.homMk f h)

theorem toFinite_of (H : Type) [HasDisjointRows L H] :
    toFinite.obj (of H) = FiniteObj.of H := rfl

theorem toFinite_toSet : toFinite (L := L) ⋙ FiniteObj.toSet = toSet := rfl

theorem forgetLabels_of (H : Type) [HasDisjointRows L H] :
    forgetLabels.obj (of H) = OffsetSet.DisjointObj.of H :=
  obj_congr (toDisjoint_toNamedDisjoint (H := H))

theorem forgetLabels_toFinite :
    forgetLabels (L := L) ⋙ OffsetSet.DisjointObj.toFinite = toFinite ⋙ FiniteObj.forgetLabels := rfl

theorem forgetLabels_toSet :
    forgetLabels (L := L) ⋙ OffsetSet.DisjointObj.toSet = toSet ⋙ SetObj.forgetLabels :=
  map_congr fun x : Disjoint L => Finite.offsets_sorted x.val

theorem relabel_comp (f : L → M) (g : M → N) :
    relabel f ⋙ relabel g = relabel (g ∘ f) :=
  map_congr (Disjoint.relabel_comp f g)

theorem relabel_toFinite (f : L → M) : relabel f ⋙ toFinite = toFinite ⋙ FiniteObj.relabel f := rfl

theorem relabel_toSet (f : L → M) : relabel f ⋙ toSet = toSet ⋙ SetObj.relabel f :=
  map_congr fun x : Disjoint L => Finite.members_relabel f x.val

theorem relabel_forgetLabels (f : L → M) : relabel f ⋙ forgetLabels = forgetLabels :=
  map_congr (Disjoint.toDisjoint_relabel f)

def relabelIdIso : relabel id ≅ 𝟭 (DisjointObj L) := mapIdIso _ Disjoint.relabel_id

variable (ι τ : Type)

abbrev forgetTags : DisjointObj (ι × τ) ⥤ DisjointObj ι := relabel Prod.fst
abbrev forgetNames : DisjointObj (ι × τ) ⥤ DisjointObj τ := relabel Prod.snd
abbrev optionalNames : DisjointObj ι ⥤ DisjointObj (Option ι) := relabel some
abbrev optionalTagged : DisjointObj (ι × τ) ⥤ DisjointObj (Option ι × τ) :=
  relabel (Prod.map some id)

theorem optional_forgetTags :
    optionalTagged ι τ ⋙ forgetTags (Option ι) τ = forgetTags ι τ ⋙ optionalNames ι :=
  (relabel_comp _ _).trans (relabel_comp (Prod.fst : ι × τ → ι) some).symm

theorem optional_forgetNames :
    optionalTagged ι τ ⋙ forgetNames (Option ι) τ = forgetNames ι τ := relabel_comp _ _

end DisjointObj
end Silmaril.OffsetSet.Named
