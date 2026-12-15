module

public import Silmaril.Prelude.CLayout.Defs
import Silmaril.Prelude.ABI.Placement.Thms
import Silmaril.Prelude.OffsetSet.Placement.Thms
import Silmaril.Proofs.Prelude.CLayout.Geometry

/-! # C object layout guarantees -/

public section
namespace Silmaril.CLayout

open OffsetSet
variable {ι κ A B : Type} {n : Nat}

@[simp] theorem aggregate_member (k : Kind) (packed : Bool) (fs : Fin n → Placement.Field)
    (i : Fin n) : (aggregate k packed fs).member i = effective packed (fs i) := by
  simp [aggregate, Layout.member]

namespace Layout
variable (l : Layout n) (i : Fin n)

theorem alignment_pos : 0 < l.alignment := l.field.positive

theorem size_aligned : l.alignment ∣ l.size := Placement.dvd_alignUp _ _

theorem member_dvd : (l.member i).align ∣ l.alignment :=
  (Placement.alignment_dvd_iff l.fields _).mp (Nat.dvd_refl _) _ (List.getElem_mem _)

theorem alignment_max (h : ∀ f ∈ l.fields, ∃ k : Nat, f.align = 2 ^ k) :
    l.alignment = (l.fields.map Placement.Field.align).foldr max 1 :=
  Placement.alignment_pow2 l.fields h

@[simp] theorem row_index : (l.row i).index = i.val :=
  Proofs.Prelude.CLayout.row_index l i

@[simp] theorem row_field : (l.row i).field = l.member i :=
  Proofs.Prelude.CLayout.row_field l i

theorem offset_aligned : (l.member i).align ∣ l.offset i :=
  Proofs.Prelude.CLayout.offset_aligned l i

theorem bound : l.offset i + (l.member i).size ≤ l.size :=
  Proofs.Prelude.CLayout.bound l i

theorem ordered (h : l.kind = .struct) (j : Fin n) (lt : i < j) :
    l.offset i + (l.member i).size ≤ l.offset j :=
  Proofs.Prelude.CLayout.ordered l i h j lt

theorem union_offset (h : l.kind = .union) : l.offset i = 0 :=
  Proofs.Prelude.CLayout.union_offset l i h

/-- A codec plan can use different labels. Only effective storage must agree. -/
theorem plan_size {α : Type*} (p : ABI.Plan α) (h : l.kind = .struct)
    (e : l.fields = p.fields) : l.size = p.endOffset true := by
  simp [size, extent, alignment, h, e, ABI.Plan.endOffset, Placement.endOffset]

theorem plan_alignment {α : Type*} (p : ABI.Plan α) (e : l.fields = p.fields) :
    l.alignment = p.alignment := congrArg Placement.alignment e

theorem plan_spans {α : Type*} (p : ABI.Plan α) (h : l.kind = .struct)
    (e : l.fields = p.fields) : l.rows.map Placement.Row.span = p.spans := by
  simp [rows, h, e, ABI.Plan.spans, Placement.spans]

end Layout

/-- Alignment-one plans have no tail gap, even if a codec disables tail padding. -/
theorem Layout.plan_width {α : Type*} (l : Layout n) (p : ABI.Plan α) (tailPad : Bool)
    (h : l.kind = .struct) (e : l.fields = p.fields) (pad : tailPad = true ∨ l.alignment = 1) :
    l.size = p.endOffset tailPad := by
  rcases pad with rfl | ha
  · exact l.plan_size p h e
  · simp [Layout.size, Layout.extent, h, ← e, ABI.Plan.endOffset, Placement.endOffset,
      show Placement.alignment l.fields = 1 from ha, ha]

theorem Record.packed_alignment (r : Record ι n) (abi : A) [ABI.Aligned abi ι]
    (h : r.packed = true) : (r.layout abi).alignment = 1 := by
  apply Nat.eq_one_of_dvd_one ((Placement.alignment_dvd_iff _ 1).mpr ?_)
  simp [Record.layout, aggregate, effective, h, Placement.Field.packed]

@[simp] theorem Record.ty_field (r : Record ι n) (abi : A) [ABI.Aligned abi ι] :
    r.ty.field abi = (r.layout abi).field := rfl

theorem Record.plan_fields (r : Record ι n) (abi : A) [ABI.Aligned abi ι] :
    (r.layout abi).fields = (if r.packed then ABI.dense abi (List.ofFn r.members)
      else ABI.natural abi (List.ofFn r.members)).fields := by
  cases h : r.packed <;> simp [Record.layout, aggregate, effective, h, ABI.dense, ABI.natural,
    List.map_ofFn, Function.comp_def] <;> rfl

@[simp] theorem Family.profile_field {k : Nat} (f : Family ι k) (abi : A) [ABI.Aligned abi ι]
    (id : Fin k) : ABI.field (f.profile abi) id = (f.layouts abi id).field := rfl

variable {a : A} {b : B} [ABI.Aligned a ι] [ABI.Aligned b κ]

/-- Agreement of leaf representations propagates through all nesting. -/
theorem Ty.field_map (f : ι → κ) (h : ∀ i, ABI.SameLayout a i b (f i)) (t : Ty ι) :
    t.field a = (t.map f).field b :=
  Proofs.Prelude.CLayout.field_map f h t

theorem Record.layout_map (f : ι → κ) (h : ∀ i, ABI.SameLayout a i b (f i)) (r : Record ι n) :
    r.layout a = (r.map f).layout b := by
  simp only [Record.layout, Record.map, Ty.field_map f h]

@[simp] theorem Ty.map_id (t : Ty ι) : t.map id = t := by
  induction t <;> simp [Ty.map, *]

@[simp] theorem Record.map_id (r : Record ι n) : r.map id = r := by
  simp [Record.map]

theorem Record.layout_congr (r : Record ι n) {a : A} {b : B} [ABI.Aligned a ι] [ABI.Aligned b ι]
    (h : ∀ i : ι, ABI.SameLayout a i b i) : r.layout a = r.layout b := by
  simpa using Record.layout_map id h r

/-- Complete leaf objects give an aligned stride at every nesting level. -/
theorem Ty.strided (abi : A) [ABI.Aligned abi ι]
    (h : ∀ i : ι, ABI.alignment abi i ∣ ABI.size abi i) (t : Ty ι) :
    (t.field abi).align ∣ (t.field abi).size := by
  induction t with
  | leaf i => exact h i
  | array _ n ih => exact Nat.dvd_mul_right_of_dvd ih n
  | record k p _ ms _ => exact (aggregate k p fun i => (ms i).field abi).size_aligned

theorem c_strided (abi : ScalarABI.Target) (t : Ty ScalarABI.CScalar) :
    (t.field abi).align ∣ (t.field abi).size :=
  Ty.strided abi (fun i => by cases abi <;> cases i <;> decide) t

theorem Ty.field_pow2 (abi : A) [ABI.Aligned abi ι]
    (h : ∀ i : ι, ∃ k : Nat, ABI.alignment abi i = 2 ^ k) (t : Ty ι) :
    ∃ k : Nat, (t.field abi).align = 2 ^ k :=
  Proofs.Prelude.CLayout.field_pow2 abi h t

/-- Both C record kinds use the strongest effective alignment at every depth. -/
theorem Record.c_alignment_max (r : Record ScalarABI.CScalar n) (abi : ScalarABI.Target) :
    (r.layout abi).alignment = ((r.layout abi).fields.map Placement.Field.align).foldr max 1 :=
  Proofs.Prelude.CLayout.c_alignment_max r abi

end Silmaril.CLayout
