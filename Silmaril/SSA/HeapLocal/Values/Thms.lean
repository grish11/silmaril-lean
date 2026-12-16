module

public import Silmaril.SSA.HeapLocal.Values.Defs

import Silmaril.Proofs.SSA.HeapLocal.Values

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Value

open _root_.SSA _root_.SSA.Nom HeapSlice HeapSlice.ValueHeap
variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]

theorem newCell_smul (b : Bool) (π : FinPerm A) (v : V) :
    newCell A V b (π • v) = π • newCell A V b v :=
  Proofs.newCell_smul b π v

/-- The value need not have empty support. Its support is included in the allocated domain. -/
theorem no_raw_allocator [Nonempty V] (f : ValueHeap A V → A) (h : FsFun A f) : ∃ w, f w ∈ w.dom :=
  Proofs.no_raw_allocator f h

/-- Every nonempty value type gives the same obstruction to Cartesian strength. -/
theorem no_cartesian_strength [Nonempty V] :
    IsEmpty (Hom (product (points A V) (T false (HeapSlice.unit A (ValueHeap A V))))
      (T false (product (points A V) (HeapSlice.unit A (ValueHeap A V))))) :=
  Proofs.no_cartesian_strength (A := A) (V := V)

noncomputable def alloc (A V : Type) [DecidableEq A] [Infinite A] [Nominal A V] (b : Bool) :
    Hom (values A V) (T b (points A V)) :=
  ⟨newCell A V b, newCell_smul b, fun _ => rfl⟩

def address (A V : Type) [DecidableEq A] [Infinite A] [Nominal A V] :
    StateK A (points A V) A (ValueHeap A V) :=
  ⟨fun p => Out.ok ∅ (p.1, p.2.1), FsFun.of_equivariant (by intro π p; simp; rfl)⟩

noncomputable def allocGlobal (A : Type) [DecidableEq A] [Infinite A] [Nominal A V] (v : V) :
    Global A A (ValueHeap A V) :=
  (realise (alloc A V false v)).bind (address A V)

theorem allocGlobal_at (v : V) (w : ValueHeap A V) (l : A) (hw : l ∉ supp w) (hv : l ∉ supp v) :
    (allocGlobal A v).val w = Out.ok {l} (w.union (single l v), l) :=
  Proofs.alloc_at v w l hw hv

end Silmaril.SSA.HeapLocal.Value
