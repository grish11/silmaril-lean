module

import Silmaril.Prelude.OffsetSet.Category.Thms
meta import Silmaril.Prelude.OffsetSet.Category.Defs

/-! # Executable normalization and the direction of offset conversions -/

namespace Silmaril.OffsetSet.CategoryExamples

open CategoryTheory CategoryTheory.Limits Opposite

-- The ordinary typeclass constructor accepts restricted format carriers.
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

end Silmaril.OffsetSet.CategoryExamples
