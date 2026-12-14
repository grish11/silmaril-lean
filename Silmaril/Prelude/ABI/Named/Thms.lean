module

public import Silmaril.Prelude.ABI.Named.Defs
public import Silmaril.Prelude.OffsetSet.Placement.Indexed.Thms
import Silmaril.Proofs.Prelude.ABI.Named.Ownership
import Silmaril.Proofs.Prelude.ABI.Named.Recovery

/-! # Disjoint field, padding and filled sets with exact erasure -/

@[expose] public section

namespace Silmaril.ABI.Plan

open OffsetSet

variable {α ι τ δ : Type*} (p : Plan α) (tailPad : Bool) (pad : Span → δ)

theorem owns_fields : Named.Owns (Named.listRows p.fieldRows) :=
  Proofs.Prelude.ABI.Named.owns_fields p

theorem owns_padding : Named.Owns (Named.listRows (p.paddingRows tailPad pad)) :=
  Proofs.Prelude.ABI.Named.owns_padding p tailPad pad

theorem owns_filled : Named.Owns (Named.listRows (p.filledRows tailPad pad)) :=
  Proofs.Prelude.ABI.Named.owns_filled p tailPad pad

/-- Field labels carry the index, alignment and original tag. -/
def fieldSet : Named.Disjoint (FieldLabel α) :=
  .ofList p.fieldRows p.owns_fields

instance : Named.HasDisjointRows (FieldLabel α) (Plan α) :=
  .ofFn fieldSet

def paddingSet : Named.Disjoint δ :=
  .ofList (p.paddingRows tailPad pad) (owns_padding p tailPad pad)

def filledSet : Named.Disjoint (FieldLabel α ⊕ δ) :=
  .ofList (p.filledRows tailPad pad) (owns_filled p tailPad pad)

/-- Pass `id` for optional named tags, or wrap mandatory names in `some`. -/
def filledNamed (f : α → Option ι × τ) : Named.Disjoint (Option ι × (FieldLabel τ ⊕ δ)) :=
  (p.filledSet tailPad pad).relabel (optionalLabel f)

theorem filledNamed_recover (q : Plan (Option ι × τ)) :
    (q.filledNamed tailPad pad id).relabel restoreLabel = q.filledSet tailPad pad := by
  rw [filledNamed, Named.Disjoint.relabel_comp,
    show restoreLabel ∘ optionalLabel id = id from funext restoreLabel_optionalLabel,
    Named.Disjoint.relabel_id]

theorem rows_filledNamed (f : α → Option ι × τ) :
    Named.rows (p.filledNamed tailPad pad f) =
      Named.relabel (optionalLabel f) (Named.rows (p.filledSet tailPad pad)) :=
  Named.Finite.members_relabel (optionalLabel f) (p.filledSet tailPad pad).val

@[simp] theorem rows_fieldSet : Named.rows p.fieldSet = Named.listRows p.fieldRows := rfl
@[simp] theorem rows_paddingSet :
    Named.rows (p.paddingSet tailPad pad) = Named.listRows (p.paddingRows tailPad pad) := rfl
@[simp] theorem rows_filledSet :
    Named.rows (p.filledSet tailPad pad) = Named.listRows (p.filledRows tailPad pad) := rfl

@[simp] theorem mem_filledSet_field (l : FieldLabel α) (s : Span) :
    (Sum.inl l, s) ∈ Named.rows (p.filledSet tailPad pad) ↔ (l, s) ∈ Named.rows p.fieldSet := by
  have h := Proofs.Prelude.ABI.Named.mem_field (p.pieces tailPad) pad l s
  rw [pieces_fields] at h
  exact h

@[simp] theorem mem_filledSet_padding (d : δ) (s : Span) :
    (Sum.inr d, s) ∈ Named.rows (p.filledSet tailPad pad) ↔
      (d, s) ∈ Named.rows (p.paddingSet tailPad pad) := by
  have h := Proofs.Prelude.ABI.Named.mem_padding (p.pieces tailPad) pad d s
  rw [pieces_padding] at h
  exact h

/-- Look up a field even when its span and tag also occur at other indices. -/
theorem lookup_iff (i : Nat) (x : α × Placement.Row) :
    p.rows[i]? = some x ↔ x.2.index = i ∧ fieldRow x ∈ Named.rows p.fieldSet :=
  Proofs.Prelude.ABI.Named.lookup p i x

/-- Forget user tags but retain exactly the placement engine's lossless index. -/
theorem fieldRows_indexed :
    p.fieldRows.map (Named.rowMap Prod.fst) = Placement.labelledRows Placement.Row.indexAlign p.fields := by
  rw [fieldRows, Placement.labelledRows, ← p.rows_erase, List.map_map, List.map_map]
  rfl

@[simp] theorem fieldSet_indexed : p.fieldSet.relabel Prod.fst = Placement.indexed p.fields :=
  Named.Disjoint.ext (congrArg Named.Finite.ofList p.fieldRows_indexed)

theorem sameGeometry_iff_indexed {β : Type*} (q : Plan β) :
    p.SameGeometry q ↔ p.fieldSet.relabel Prod.fst = q.fieldSet.relabel Prod.fst := by
  rw [fieldSet_indexed, fieldSet_indexed, Placement.indexed_injective.eq_iff]

theorem fieldSet_injective : Function.Injective (@fieldSet α) := by
  intro p q h
  refine rows_injective (List.ext_getElem? fun i => Option.ext fun x => ?_)
  rw [lookup_iff, lookup_iff, h]

theorem filledSet_injective : Function.Injective (fun p : Plan α => p.filledSet tailPad pad) := by
  rintro p q (h : p.filledSet tailPad pad = q.filledSet tailPad pad)
  refine fieldSet_injective (Named.Disjoint.ext (Named.Finite.ext (Set.ext fun ⟨l, s⟩ => ?_)))
  exact (p.mem_filledSet_field tailPad pad l s).symm.trans (h ▸ q.mem_filledSet_field tailPad pad l s)

theorem filledNamed_injective :
    Function.Injective (fun q : Plan (Option ι × τ) => q.filledNamed tailPad pad id) := by
  intro x y h
  apply filledSet_injective tailPad pad
  simpa only [filledNamed_recover] using congrArg (fun s => s.relabel restoreLabel) h

@[simp] theorem offsets_fieldSet : offsets p.fieldSet = offsets p.spans := by
  rw [← Named.erase_rows, rows_fieldSet, Named.erase_listRows, fieldRows_spans]

@[simp] theorem offsets_plan : offsets p = offsets p.spans := p.offsets_fieldSet

@[simp] theorem offsets_paddingSet : offsets (p.paddingSet tailPad pad) = offsets (p.padding tailPad) := by
  rw [← Named.erase_rows, rows_paddingSet, Named.erase_listRows, paddingRows_spans]

@[simp] theorem offsets_filledSet : offsets (p.filledSet tailPad pad) = offsets (p.filled tailPad) := by
  rw [← Named.erase_rows, rows_filledSet, Named.erase_listRows, filledRows_spans]

@[simp] theorem offsets_filledNamed (f : α → Option ι × τ) :
    offsets (p.filledNamed tailPad pad f) = offsets (p.filled tailPad) := by
  change offsets (((p.filledSet tailPad pad).val.relabel (optionalLabel f)).sorted) = _
  rw [Named.Finite.sorted_relabel]
  exact offsets_filledSet _ _ _

theorem fieldSet_fits : Fits p.fieldSet 0 p.extent :=
  (Placement.spans_fits p.fields).congr p.offsets_fieldSet.symm

theorem filledSet_partition : Partition (p.filledSet tailPad pad) 0 (p.endOffset tailPad) :=
  (Placement.filled_partition p.fields tailPad).congr (p.offsets_filledSet tailPad pad).symm

theorem filledSet_fits : Fits (p.filledSet tailPad pad) 0 (p.endOffset tailPad) :=
  (Placement.filled_fits p.fields tailPad).congr (p.offsets_filledSet tailPad pad).symm

theorem filledNamed_partition (f : α → Option ι × τ) :
    Partition (p.filledNamed tailPad pad f) 0 (p.endOffset tailPad) :=
  (Placement.filled_partition p.fields tailPad).congr (p.offsets_filledNamed tailPad pad f).symm

theorem filledNamed_fits (f : α → Option ι × τ) :
    Fits (p.filledNamed tailPad pad f) 0 (p.endOffset tailPad) :=
  (Placement.filled_fits p.fields tailPad).congr (p.offsets_filledNamed tailPad pad f).symm

theorem padded_union :
    offsets (p.filledSet tailPad pad) = offsets p.fieldSet ∪ offsets (p.paddingSet tailPad pad) := by
  rw [offsets_filledSet, offsets_fieldSet, offsets_paddingSet]
  exact Placement.filled_offsets _ _

theorem padding_complement :
    covered (p.paddingSet tailPad pad) = Set.Ico 0 (p.endOffset tailPad) \ covered p.fieldSet := by
  rw [covered_congr p.offsets_fieldSet, covered_congr (p.offsets_paddingSet tailPad pad)]
  exact Placement.covered_padding _ _

end Silmaril.ABI.Plan
