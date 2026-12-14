module

public import Silmaril.Prelude.OffsetSet.Category.Defs
public import Silmaril.Prelude.OffsetSet.Thms

/-! # Exact conversions and universal offset layouts -/

@[expose] public section

namespace Silmaril.OffsetSet

open CategoryTheory CategoryTheory.Limits Opposite
open Image (SpecificObj)

namespace SetObj

def homMk {X Y : SetObj} (f : X.obj.carrier → Y.obj.carrier)
    (h : ∀ x, pairs Y (f x) = pairs X x) : X ⟶ Y :=
  ObjectProperty.homMk ⟨f, h⟩

theorem preserves {X Y : SetObj} (f : X ⟶ Y) (x : X.obj.carrier) :
    pairs Y (f.hom.fn x) = pairs X x := f.hom.respects x

abbrev terminal : IsTerminal normal := SpecificObj.rawTerminal (Set Span)
abbrev opInitial : IsInitial (op normal) := terminal.op

theorem normalize_unique {X : SetObj} (f : X ⟶ normal) : f = normalize X :=
  terminal.hom_ext _ _

theorem normal_not_initial : ¬ Nonempty (IsInitial normal) :=
  SpecificObj.not_initial_of_point normal (∅ : Set Span)

end SetObj

namespace FiniteObj

/-- Equality of pair sets determines the entire sorted representation. -/
def fullyFaithfulToSet : toSet.FullyFaithful :=
  SpecificObj.fullyFaithfulMapValue offsets (fun _ _ h => Sorted.ext h)

def homMk {X Y : FiniteObj} (f : X.obj.carrier → Y.obj.carrier)
    (h : ∀ x, pairs Y (f x) = pairs X x) : X ⟶ Y :=
  fullyFaithfulToSet.preimage (SetObj.homMk f h)

theorem preserves {X Y : FiniteObj} (f : X ⟶ Y) (x : X.obj.carrier) :
    pairs Y (f.hom.fn x) = pairs X x := SetObj.preserves (toSet.map f) x

theorem pairs_of (H : Type) [HasFiniteOffsets H] (x : H) :
    pairs (of H) x = offsets x :=
  offsets_toSorted x

abbrev terminal : IsTerminal normal := SpecificObj.rawTerminal Sorted
abbrev opInitial : IsInitial (op normal) := terminal.op

theorem normalize_unique {X : FiniteObj} (f : X ⟶ normal) : f = normalize X :=
  terminal.hom_ext _ _

theorem normal_not_initial : ¬ Nonempty (IsInitial normal) :=
  SpecificObj.not_initial_of_point normal (OffsetSet.normalize [])

theorem toSet_of (H : Type) [HasFiniteOffsets H] : toSet.obj (of H) = SetObj.of H :=
  congrArg (fun g : H → Set Span => SpecificObj.ofFn _ H g (fun _ => True) fun _ => trivial)
    (funext (offsets_toSorted (α := H)))

theorem toSet_forget : toSet ⋙ SetObj.forget = forget := rfl

theorem normalize_toSet (X : FiniteObj) :
    toSet.map (normalize X) ≫ SetObj.normalize (toSet.obj normal) =
      SetObj.normalize (toSet.obj X) := rfl

/-- The list conversion returns the canonical order. A round trip from an
arbitrary list may drop duplicates and reorder its entries. -/
def toLists : normal ⟶ lists :=
  ObjectProperty.homMk ⟨Sorted.spans, normalize_spans⟩

theorem toLists_normalize : toLists ≫ normalize lists = 𝟙 normal := terminal.hom_ext _ _

theorem offsets_toFinset (x : Sorted) : offsets (toFinset x) = offsets x :=
  Set.ext (mem_toFinset x)

theorem toFinset_ofFinset (xs : Finset Span) : toFinset (ofFinset xs) = xs :=
  Finset.ext fun s => (mem_toFinset _ s).trans (by rw [offsets_ofFinset]; rfl)

/-- The finset and sorted presentations are interchangeable as objects. -/
def finsetIso : finsets ≅ normal where
  hom := normalize finsets
  inv := ObjectProperty.homMk ⟨toFinset (α := Sorted), fun x =>
    Sorted.ext ((offsets_ofFinset _).trans (offsets_toFinset x))⟩
  hom_inv_id := ObjectProperty.hom_ext _ (Image.SpecificBundle.Hom.ext (funext toFinset_ofFinset))
  inv_hom_id := terminal.hom_ext _ _

end FiniteObj

namespace DisjointObj

def fullyFaithfulToFinite : toFinite.FullyFaithful :=
  SpecificObj.fullyFaithfulMapValue SortedDisjoint.layout
    fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; rfl

def fullyFaithfulToSet : toSet.FullyFaithful :=
  fullyFaithfulToFinite.comp FiniteObj.fullyFaithfulToSet

def homMk {X Y : DisjointObj} (f : X.obj.carrier → Y.obj.carrier)
    (h : ∀ x, pairs Y (f x) = pairs X x) : X ⟶ Y :=
  fullyFaithfulToSet.preimage (SetObj.homMk f h)

theorem preserves {X Y : DisjointObj} (f : X ⟶ Y) (x : X.obj.carrier) :
    pairs Y (f.hom.fn x) = pairs X x := SetObj.preserves (toSet.map f) x

theorem pairs_of (H : Type) [HasDisjointOffsets H] (x : H) :
    pairs (of H) x = offsets x := offsets_toDisjoint x

abbrev terminal : IsTerminal normal := SpecificObj.rawTerminal SortedDisjoint
abbrev opInitial : IsInitial (op normal) := terminal.op

theorem normalize_unique {X : DisjointObj} (f : X ⟶ normal) : f = normalize X :=
  terminal.hom_ext _ _

theorem normal_not_initial : ¬ Nonempty (IsInitial normal) :=
  SpecificObj.not_initial_of_point normal ⟨⟨[], .nil⟩, ⟨fun h => (List.not_mem_nil h).elim⟩⟩

theorem toFinite_of (H : Type) [HasDisjointOffsets H] :
    toFinite.obj (of H) = FiniteObj.of H := rfl

theorem toSet_of (H : Type) [HasDisjointOffsets H] : toSet.obj (of H) = SetObj.of H :=
  FiniteObj.toSet_of H

theorem toFinite_toSet : toFinite ⋙ FiniteObj.toSet = toSet := rfl

theorem toFinite_forget : toFinite ⋙ FiniteObj.forget = forget := rfl

theorem toSet_forget : toSet ⋙ SetObj.forget = forget := rfl

theorem normalize_toFinite (X : DisjointObj) :
    toFinite.map (normalize X) ≫ FiniteObj.normalize (toFinite.obj normal) =
      FiniteObj.normalize (toFinite.obj X) := rfl

theorem normalize_toSet (X : DisjointObj) :
    toSet.map (normalize X) ≫ SetObj.normalize (toSet.obj normal) =
      SetObj.normalize (toSet.obj X) := rfl

end DisjointObj
end Silmaril.OffsetSet
