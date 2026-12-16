module

public import Silmaril.SSA.HeapLocal.Values.Defs

public section

namespace Silmaril.SSA.HeapLocal.Value.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice HeapSlice.ValueHeap
variable {A V : Type} [DecidableEq A] [Infinite A] [Nominal A V]

theorem newCell_smul (b : Bool) (π : FinPerm A) (v : V) :
    newCell A V b (π • v) = π • newCell A V b v := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) v)
  have hm : π l ∉ supp (𝔸 := A) (π • v) := by simpa [supp_smul] using hl
  rw [newCell_eq A V b v hl, newCell_eq A V b _ hm]
  refine Local.ext ((laws A (ValueHeap A V)).fixed π).symm ?_
  change _ = π • Out.ok {l} (l, v)
  rw [Out.smul_ok, Finset.map_singleton]; rfl

/-- The value need not have empty support. Its support is included in the allocated domain. -/
theorem no_raw_allocator [Nonempty V] (f : ValueHeap A V → A) (h : FsFun A f) : ∃ w, f w ∈ w.dom := by
  obtain ⟨s, hs⟩ := h
  let v := Classical.choice (inferInstance : Nonempty V)
  let d := s ∪ supp (𝔸 := A) v
  let w : ValueHeap A V := ⟨d, fun a => if a ∈ d then some v else none, by simp⟩
  have hw : supp (𝔸 := A) w ⊆ d := by
    intro a ha
    rw [ValueHeap.supp_eq, mem_names] at ha
    rcases ha with ha | ⟨k, z, e, ha⟩
    · exact ha
    · have hk : k ∈ d := present e
      have he : v = z := by simpa [w, hk] using e
      exact Finset.mem_union_right _ (he.symm ▸ ha)
  have h' := (Seg.supp_apply_subset hs w).trans (Finset.union_subset Finset.subset_union_left hw)
  rw [supp_name] at h'
  exact ⟨w, h' (Finset.mem_singleton_self _)⟩

theorem alloc_at (v : V) (w : ValueHeap A V) (l : A) (hw : l ∉ supp w) (hv : l ∉ supp v) :
    Out.bind (onExtensions (newCell A V false v) w) (fun p => Out.ok ∅ (p.1, p.2.1)) =
      Out.ok {l} (w.union (single l v), l) := by
  have hd : Disjoint (single l v).dom w.dom :=
    Finset.disjoint_singleton_left.mpr fun e => hw (dom_subset_supp w e)
  rw [newCell_eq A V false v hv, onExtensions_join _ (SepAlg.join_comm (SepAlg.join_emp w))]
  change Out.bind (frame (points A V) (Out.ok {l} (l, v)) w) _ = _
  rw [frame_ok (X := points A V) (l, v) w (Finset.disjoint_singleton_left.mpr hw),
    Out.equivariant_bind_ok (by intro π p; simp; rfl), Out.hide_ok, Finset.union_empty]
  exact congrArg (fun h => Out.ok {l} (h, l)) (ValueHeap.union_comm hd)

/-- Every nonempty value type gives the same obstruction to Cartesian strength. -/
theorem no_cartesian_strength [Nonempty V] :
    IsEmpty (Hom (product (points A V) (T false (HeapSlice.unit A (ValueHeap A V))))
      (T false (product (points A V) (HeapSlice.unit A (ValueHeap A V))))) := by
  constructor
  intro f
  let x : points A V := (Classical.choice (inferInstance : Nonempty A), Classical.choice (inferInstance : Nonempty V))
  let p : product (points A V) (T false (HeapSlice.unit A (ValueHeap A V))) :=
    ⟨x, free A V false x, (points A V).fp x, rfl, rfl⟩
  rcases Out.fresh (f p).run ∅ with h | ⟨_, y, _⟩
  · cases failure_iff.mp (h ▸ (f p).valid)
  · have he := congrArg ValueHeap.dom (y.join.1.trans y.join.2.symm)
    exact Finset.singleton_ne_empty _ he

end Silmaril.SSA.HeapLocal.Value.Proofs
