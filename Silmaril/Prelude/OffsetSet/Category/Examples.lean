module

import Silmaril.Prelude.OffsetSet.Category.Map.Thms
meta import Silmaril.Prelude.OffsetSet.Category.Defs

/-! # Executable normalization and the direction of offset conversions -/

namespace Silmaril.OffsetSet.CategoryExamples

open CategoryTheory CategoryTheory.Limits Opposite

-- Bundling the layout must leave unrelated carrier instances available to typeclass search.
private class Label (H : Type) where
  label : H → String

example (H : Type) [HasOffsets H] [Label H] : Label (SetObj.of H).obj.carrier := inferInstance
example (H : Type) [HasFiniteOffsets H] [Label H] :
    Label (FiniteObj.of H).obj.carrier := inferInstance
example (H : Type) [HasDisjointOffsets H] [Label H] :
    Label (DisjointObj.of H).obj.carrier := inferInstance

-- Instance search must see the original carrier even through successive functors.
example (H : Type) [HasDisjointOffsets H] [Label H] :
    Label (DisjointObj.toFinite.obj (DisjointObj.of H)).obj.carrier := inferInstance

example (H : Type) [HasDisjointOffsets H] [Label H]
    (x : (FiniteObj.toSet.obj (DisjointObj.toFinite.obj (DisjointObj.of H))).obj.carrier) :
    String := Label.label x

-- Metadata is irrelevant to the selected layout.
structure Tagged where
  name : String
  layout : SortedDisjoint

local instance : HasDisjointOffsets Tagged := HasDisjointOffsets.ofFn Tagged.layout

example (x : Tagged) :
    (DisjointObj.normalize (DisjointObj.of Tagged)).hom.fn x = x.layout := rfl

example (x : Tagged) :
    (DisjointObj.opNormalize (DisjointObj.of Tagged)).unop.hom.fn x = x.layout := rfl

example (X : ReverseDisjointObj) (f : op DisjointObj.normal ⟶ X) :
    f = DisjointObj.opInitial.to X := DisjointObj.opInitial.hom_ext _ _

-- Duplicate pairs collapse. Equal starts with different sizes remain distinct.
#guard ((FiniteObj.normalize (FiniteObj.of (List Span))).hom.fn
  [⟨4, 2⟩, ⟨4, 0⟩, ⟨1, 3⟩, ⟨4, 2⟩]).spans == [⟨1, 3⟩, ⟨4, 0⟩, ⟨4, 2⟩]

-- A zero-width marker is observable even though it covers no bytes.
def marker : List Span := [⟨7, 0⟩]

theorem same_coverage : covered marker = covered ([] : List Span) := by
  ext i
  simp [marker, covered, bytes, Span.stop]

theorem distinct_layouts : offsets marker ≠ offsets ([] : List Span) := by
  intro e
  have h := Set.ext_iff.mp e (Span.mk 7 0)
  simp [marker] at h

-- A carrier for one fixed layout need not implement any other layout.
def fixed (xs : List Span) : FiniteObj :=
  letI : HasFiniteOffsets Unit := HasFiniteOffsets.ofFn fun _ => normalize xs
  FiniteObj.of Unit

theorem cannot_drop_marker : ¬ Nonempty (fixed marker ⟶ fixed []) := by
  rintro ⟨f⟩
  exact distinct_layouts ((offsets_normalize marker).symm.trans
    ((FiniteObj.preserves f ()).symm.trans (offsets_normalize [])))

example : ¬ Nonempty (FiniteObj.normal ⟶ fixed []) := fun ⟨f⟩ =>
  cannot_drop_marker ⟨FiniteObj.normalize (fixed marker) ≫ f⟩

example : DisjointObj.toFinite.op ⋙ FiniteObj.toSet.op = DisjointObj.toSet.op := rfl

example : SetObj.of (Set Span) = SetObj.normal := rfl
example : FiniteObj.of Sorted = FiniteObj.normal := rfl
example : DisjointObj.of SortedDisjoint = DisjointObj.normal := rfl

example : FiniteObj.of (List (Nat × Nat)) ⟶ FiniteObj.finsets :=
  FiniteObj.normalize _ ≫ FiniteObj.finsetIso.inv

example : SetObj.of (Set (Nat × Nat)) ⟶ SetObj.normal := SetObj.normalize _

-- On their respective graph families each inverse is the core conversion.
example (x : Functional) : FiniteObj.partialMapIso.inv.hom.fn x = partialMapEquiv.symm x := rfl
example (x : PositiveFunctional) : FiniteObj.finsuppIso.inv.hom.fn x = finsuppEquiv.symm x := rfl

theorem marker_not_finsupp (f : Nat →₀ Nat) : offsets f ≠ offsets marker := by
  intro e
  have h : Span.mk 7 0 ∈ offsets f := by rw [e]; simp [marker]
  exact Nat.lt_irrefl 0 ((mem_offsets_finsupp _ _).mp h).2

theorem no_total_finsupp_conversion : ¬ Nonempty (FiniteObj.normal ⟶ FiniteObj.finsupps) := by
  rintro ⟨f⟩
  exact marker_not_finsupp _ ((offsets_toSorted (α := Nat →₀ Nat) _).symm.trans
    ((FiniteObj.preserves f (normalize marker)).trans (offsets_normalize marker)))

end Silmaril.OffsetSet.CategoryExamples
