module

public import Silmaril.SSA.HeapLocal.Allocation.Thms

/-! # One-cell programs with arbitrary nominal values, heap note §4.1 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Value

open _root_.SSA _root_.SSA.Nom HeapSlice HeapSlice.ValueHeap
variable (A V : Type) [DecidableEq A] [Nominal A V]

abbrev values := pure A (ValueHeap A V) V

def view : Hom (points A V) (tensor (values A V) (points A V)) where
  toFun p := ⟨p.2, p, (points A V).fp p, SepAlg.join_comm (SepAlg.join_emp _)⟩
  map_smul _ _ := Split.Pair.ext rfl rfl
  map_fp _ := rfl

variable [Infinite A] (b : Bool)

def read : Hom (points A V) (T b (tensor (values A V) (points A V))) :=
  (view A V).comp (HeapLocal.unit b _)

def write : Hom (tensor (values A V) (points A V)) (T b (points A V)) where
  toFun p := ⟨p.fp, Out.ok ∅ (p.snd.1, p.fst), .success ∅ _ (by
    rw [Store.join_dom (A := A) p.join]
    exact Finset.sdiff_subset.trans Finset.subset_union_right)⟩
  map_smul π p := Local.ext rfl (by
    change _ = π • Out.ok ∅ (p.snd.1, p.fst)
    rw [Out.smul_ok, Finset.map_empty]; rfl)
  map_fp _ := rfl

def free : Hom (points A V) (T b (HeapSlice.unit A (ValueHeap A V))) where
  toFun x := ⟨(points A V).fp x, Out.ok ∅ (), .success ∅ _ (Finset.sdiff_subset.trans (Finset.empty_subset _))⟩
  map_smul π x := Local.ext ((points A V).fp_smul π x) (by
    change _ = π • Out.ok (X := (HeapSlice.unit A (ValueHeap A V)).carrier) ∅ ()
    rw [Out.smul_ok, Finset.map_empty]; rfl)
  map_fp _ := rfl

def cell (v : V) (l : A) : T b (points A V) :=
  ⟨empty, Out.ok {l} (l, v), .success {l} _ (by simp [points, single])⟩

noncomputable def newCell (v : V) : T b (points A V) :=
  cell A V b v (Infinite.exists_notMem_finset (supp (𝔸 := A) v)).choose

theorem newCell_eq (v : V) {l : A} (h : l ∉ supp v) : newCell A V b v = cell A V b v l :=
  Local.ext rfl (private_cell v (Infinite.exists_notMem_finset (supp (𝔸 := A) v)).choose_spec h)

end Silmaril.SSA.HeapLocal.Value
