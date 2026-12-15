module

import Silmaril.Prelude.OffsetSet.Named.Category.Thms
meta import Silmaril.Prelude.OffsetSet.Named.Category.Defs

/-! # Compiled consumer guide for labelled layouts -/

namespace Silmaril.OffsetSet.Named.Examples

open CategoryTheory Opposite

-- Distinct anonymous padding fields, two zero-size fields at the same
-- offset, and an ordinary payload. Tags are retained on every row.
def fields : List (OptionalTaggedRow Nat Bool) :=
  [((some 0, true), ⟨0, 2⟩), ((none, false), ⟨2, 1⟩), ((none, false), ⟨3, 1⟩),
   ((some 1, true), ⟨4, 0⟩), ((some 2, true), ⟨4, 0⟩)]

def layout : Disjoint (Option Nat × Bool) := Disjoint.ofCheck fields (by decide)

#guard (toSorted layout).spans == [⟨0, 2⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨4, 0⟩]
#guard layout.val.toFinset.card == 5
#guard (layout.relabel Prod.snd).val.toFinset.card == 4

example : UniqueNames Prod.fst (rows layout) where
  unique := by
    change ∀ {p q : OptionalTaggedRow Nat Bool} {n : Nat},
      p ∈ fields → q ∈ fields → p.1.1 = some n → q.1.1 = some n → p = q
    simp [fields]; grind

example : Disjoint.finsetEquiv.symm (Disjoint.finsetEquiv layout) = layout :=
  Disjoint.finsetEquiv.symm_apply_apply _

-- The span projection runs even for function-valued labels.
def callbacks : List (Row (Nat → Nat)) := [(Nat.succ, ⟨8, 0⟩), (id, ⟨0, 8⟩)]
#guard (toSorted callbacks).spans == [⟨0, 8⟩, ⟨8, 0⟩]

-- Unlabelled disjointness alone misses two labels on one positive field.
def collision : List (Row Bool) := [(false, ⟨0, 1⟩), (true, ⟨0, 1⟩)]

theorem collision_disjoint : PairwiseDisjoint (erase (listRows collision)) where
  unique := by
    rintro s t _ ⟨a, ha⟩ ⟨b, hb⟩ _ _
    simp [listRows, collision] at ha hb
    grind

theorem collision_not_owned : ¬ Owns (listRows collision) := by
  intro h
  have u := ((owns_iff _).1 h).2 (s := ⟨0, 1⟩) (l := false) (k := true)
  exact Bool.false_ne_true (u (by simp [listRows, collision]) (by simp [listRows, collision]) (by decide))

-- Forgetting a label or refinement preserves the carrier's own instances.
section

variable (L H : Type) [HasDisjointRows L H]

example (x : (DisjointObj.forgetLabels.obj (DisjointObj.of (L := L) H)).obj.carrier) :
    SortedDisjoint := toDisjoint x

example (x : (DisjointObj.toFinite.obj (DisjointObj.of (L := L) H)).obj.carrier) :
    Sorted := toSorted x

example [Repr H] :
    Repr (OffsetSet.FiniteObj.toSet.obj (FiniteObj.forgetLabels.obj
      (DisjointObj.toFinite.obj (DisjointObj.of (L := L) H)))).obj.carrier := inferInstance

end

-- Attach a fixed schema to a carrier. It need not realize every layout.
structure Header where
  payload : UInt16

local instance : HasDisjointRows (Option Nat × Bool) Header :=
  HasDisjointRows.ofFn fun _ => layout

example : HasRows (Option Nat × Bool) (SetObj.of Header).obj.carrier := inferInstance
example : HasFiniteOffsets (FiniteObj.of Header).obj.carrier := inferInstance
example : HasDisjointOffsets (DisjointObj.of Header).obj.carrier := inferInstance
example (x : Header) : PairwiseDisjoint x := inferInstance

example (x : Header) : (DisjointObj.normalize (DisjointObj.of Header)).hom.fn x = layout := rfl

example (x : Header) :
    (DisjointObj.opNormalize (DisjointObj.of Header)).unop.hom.fn x = layout := rfl

example : DisjointObj.forgetLabels.obj (DisjointObj.of Header) = OffsetSet.DisjointObj.of Header :=
  DisjointObj.forgetLabels_of Header

example (L : Type) (X : DisjointObj L) (f : op (DisjointObj.normal L) ⟶ op X) :
    f = DisjointObj.opNormalize X := (DisjointObj.opInitial L).hom_ext _ _

end Silmaril.OffsetSet.Named.Examples
