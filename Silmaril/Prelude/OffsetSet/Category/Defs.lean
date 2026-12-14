module

public import Silmaril.Prelude.OffsetSet.Defs
public import Silmaril.Prelude.Image.Category.Projection.Thms

/-! # Categories of offset-set carriers

Each point denotes one layout. Finite objects carry an actual strictly sorted
list. Arrows are forward functions preserving the projection. Opposite arrows
perform exactly the same conversion from their target back to their source.

The three `of` abbreviations expose the carrier of the graph bundle directly
so typeclass search can reuse instances on the original type.
-/

@[expose] public section

namespace Silmaril.OffsetSet

open CategoryTheory Opposite
open Image (SpecificObj)

/-- Possibly infinite sets of offset and size pairs. -/
abbrev SetObj := SpecificObj (Set Span)

/-- Finite sets with a computational, strictly lexicographically sorted representation. -/
abbrev FiniteObj := SpecificObj Sorted

/-- Finite sets with pairwise disjoint ranges. -/
abbrev DisjointObj := SpecificObj SortedDisjoint

abbrev ReverseSetObj := SetObjᵒᵖ
abbrev ReverseFiniteObj := FiniteObjᵒᵖ
abbrev ReverseDisjointObj := DisjointObjᵒᵖ

namespace SetObj

abbrev of (H : Type) [HasOffsets H] : SetObj :=
  ⟨@Image.SpecificBundle.mk _ H (Image.ofFn offsets) (Canon.ofFn offsets), fun _ => trivial⟩

abbrev pairs (X : SetObj) : X.obj.carrier → Set Span := X.obj.value

abbrev normal : SetObj := SpecificObj.raw (Set Span)
abbrev normalize (X : SetObj) : X ⟶ normal := SpecificObj.toRaw _ X
abbrev opNormalize (X : SetObj) : op normal ⟶ op X := (normalize X).op
abbrev forget : SetObj ⥤ Type := SpecificObj.forget

end SetObj

namespace FiniteObj

abbrev of (H : Type) [HasFiniteOffsets H] : FiniteObj :=
  ⟨@Image.SpecificBundle.mk _ H (Image.ofFn toSorted) (Canon.ofFn toSorted), fun _ => trivial⟩

abbrev lists : FiniteObj := of (List Span)
abbrev finsets : FiniteObj := of (Finset Span)

abbrev toSet : FiniteObj ⥤ SetObj := SpecificObj.mapValue offsets
abbrev pairs (X : FiniteObj) : X.obj.carrier → Set Span := SetObj.pairs (toSet.obj X)

abbrev normal : FiniteObj := SpecificObj.raw Sorted
abbrev normalize (X : FiniteObj) : X ⟶ normal := SpecificObj.toRaw _ X
abbrev opNormalize (X : FiniteObj) : op normal ⟶ op X := (normalize X).op
abbrev forget : FiniteObj ⥤ Type := SpecificObj.forget

end FiniteObj

namespace DisjointObj

abbrev of (H : Type) [HasDisjointOffsets H] : DisjointObj :=
  ⟨@Image.SpecificBundle.mk _ H (Image.ofFn toDisjoint) (Canon.ofFn toDisjoint), fun _ => trivial⟩

abbrev toFinite : DisjointObj ⥤ FiniteObj := SpecificObj.mapValue SortedDisjoint.layout
abbrev toSet : DisjointObj ⥤ SetObj := SpecificObj.mapValue (offsets ∘ SortedDisjoint.layout)
abbrev pairs (X : DisjointObj) : X.obj.carrier → Set Span := SetObj.pairs (toSet.obj X)

abbrev normal : DisjointObj := SpecificObj.raw SortedDisjoint
abbrev normalize (X : DisjointObj) : X ⟶ normal := SpecificObj.toRaw _ X
abbrev opNormalize (X : DisjointObj) : op normal ⟶ op X := (normalize X).op
abbrev forget : DisjointObj ⥤ Type := SpecificObj.forget

end DisjointObj
end Silmaril.OffsetSet
