module

public import Silmaril.Prelude.CLayout.Defs
import Silmaril.Prelude.OffsetSet.Placement.Thms
import Silmaril.Prelude.ABI.Placement.Thms

public section
namespace Silmaril.Proofs.Prelude.CLayout

open Silmaril.CLayout Silmaril.OffsetSet
open Placement (Field Row)

variable {n : Nat} (l : Layout n) (i : Fin n)

private theorem union_row (h : l.kind = .union) :
    l.row i = ⟨i.val, ⟨0, (l.member i).size⟩, (l.member i).align, (l.member i).positive⟩ := by
  simp only [Layout.row, Layout.rows, h, List.getElem_mapIdx, Layout.member]

theorem row_index : (l.row i).index = i.val := by
  cases h : l.kind with
  | union => rw [union_row l i h]
  | struct => simp only [Layout.row, Layout.rows, h, Placement.place_index]

theorem row_field : (l.row i).field = l.member i := by
  cases h : l.kind with
  | union => rw [union_row l i h]; rfl
  | struct =>
    have e := congrArg (fun fs : List Field => fs[i.val]?) (Placement.place_fields l.fields)
    simpa [-Placement.place_fields, Layout.row, Layout.rows, Layout.member, h, l.length_eq] using e

theorem union_offset (h : l.kind = .union) : l.offset i = 0 := by
  simp only [Layout.offset, union_row l i h]

theorem offset_aligned : (l.member i).align ∣ l.offset i := by
  cases h : l.kind with
  | union => simp [union_offset l i h]
  | struct =>
    rw [← row_field l i]
    exact Placement.place_aligned l.fields (l.row i) (by simp [Layout.row, Layout.rows, h])

private theorem le_maxSize {f : Field} {fs : List Field} (h : f ∈ fs) :
    f.size ≤ (fs.map Field.size).foldr max 0 := by
  induction fs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem bound : l.offset i + (l.member i).size ≤ l.size := by
  apply le_trans (b := l.extent) _ (Placement.le_alignUp _ l.field.positive)
  cases h : l.kind with
  | union =>
    simpa [union_offset l i h, Layout.extent, h] using
      le_maxSize (f := l.member i) (fs := l.fields) (List.getElem_mem _)
  | struct =>
    have hm : l.row i ∈ Placement.place l.fields := by simp [Layout.row, Layout.rows, h]
    have hb := (Placement.spans_fits l.fields).within (l.row i).span (List.mem_map.mpr ⟨_, hm, rfl⟩)
    rw [← row_field l i]
    simpa [Layout.offset, Layout.extent, h, Row.field, Span.stop] using hb.2

theorem ordered (h : l.kind = .struct) (j : Fin n) (lt : i < j) :
    l.offset i + (l.member i).size ≤ l.offset j := by
  have pw : l.rows.Pairwise (fun a b => a.span.stop ≤ b.span.start) := by
    simpa only [Layout.rows, h] using Placement.place_ordered l.fields
  rw [← row_field l i]
  exact List.pairwise_iff_getElem.mp pw i.val j.val (by simp) (by simp) lt

private theorem effective_pow2 (packed : Bool) (f : Field) (h : ∃ k : Nat, f.align = 2 ^ k) :
    ∃ k : Nat, (effective packed f).align = 2 ^ k := by
  cases packed
  · exact h
  · exact ⟨0, rfl⟩

private theorem aggregate_pow2 (k : Kind) (p : Bool) (fs : Fin n → Field)
    (h : ∀ i, ∃ a : Nat, (fs i).align = 2 ^ a) :
    ∀ f ∈ (aggregate k p fs).fields, ∃ a : Nat, f.align = 2 ^ a := by
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
  exact effective_pow2 p _ (h i)

theorem field_pow2 {ι A : Type} (abi : A) [ABI.Aligned abi ι]
    (h : ∀ i : ι, ∃ k : Nat, ABI.alignment abi i = 2 ^ k) (t : Ty ι) :
    ∃ k : Nat, (t.field abi).align = 2 ^ k := by
  induction t with
  | leaf i => exact h i
  | array _ _ ih => exact ih
  | record k p _ ms ih =>
    exact Placement.alignment_is_pow2 _ (aggregate_pow2 k p (fun i => (ms i).field abi) ih)

theorem c_alignment_max (r : Record ScalarABI.CScalar n) (abi : ScalarABI.Target) :
    (r.layout abi).alignment = ((r.layout abi).fields.map Field.align).foldr max 1 := by
  have storage (s : ScalarABI.Storage) : ∃ k : Nat, s.align = 2 ^ k := by
    cases s <;> first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
  apply Placement.alignment_pow2
  exact aggregate_pow2 r.kind r.packed (fun i => (r.members i).field abi)
    (fun i => field_pow2 abi (fun id => storage (abi.c id)) (r.members i))

variable {A B ι κ : Type} {a : A} {b : B} [ABI.Aligned a ι] [ABI.Aligned b κ]

theorem field_map (f : ι → κ) (h : ∀ i, ABI.SameLayout a i b (f i)) (t : Ty ι) :
    t.field a = (t.map f).field b := by
  induction t with
  | leaf i => exact (ABI.field_eq_iff i (f i)).mpr (h i)
  | array t n ih => simp [Ty.field, Ty.map, ih]
  | record k p n ms ih => simp only [Ty.map, Ty.field, ih]

end Silmaril.Proofs.Prelude.CLayout
