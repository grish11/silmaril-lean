module

public import Silmaril.Prelude.OffsetSet.Placement.Indexed.Defs
import Silmaril.Proofs.Prelude.OffsetSet.Placement.Indexed

/-! # Recovering a layout from a set of indexed rows -/

public section
namespace Silmaril.OffsetSet.Placement

variable {L : Type*}

@[simp] theorem rows_withLabels (label : Row → L) (fs : List Field) :
    Named.rows (withLabels label fs) = Named.listRows (labelledRows label fs) := rfl

@[simp] theorem offsets_withLabels (label : Row → L) (fs : List Field) :
    offsets (withLabels label fs) = offsets (spans fs) := by
  rw [← Named.erase_rows, rows_withLabels, Named.erase_listRows, labelledRows_spans]

theorem labelledRows_eq (label : Row → L) (key : L → Nat)
    (hk : ∀ r, key (label r) = r.index) {fs gs : List Field}
    (h : withLabels label fs = withLabels label gs) :
    labelledRows label fs = labelledRows label gs :=
  Proofs.Prelude.OffsetSet.Placement.labelledRows_eq label key hk h

/-- Decode the size from the span and the alignment from the tag. -/
theorem indexed_recover (fs : List Field) :
    fields? ((labelledRows Row.indexAlign fs).map fun p => (p.2.length, p.1.2)) = some fs := by
  apply (fields?_eq_some _ _).mpr
  simpa only [labelledRows, List.map_map, Function.comp_def, Row.indexAlign, Row.field, Field.toPair]
    using congrArg (List.map Field.toPair) (place_fields fs).symm

theorem indexed_injective : Function.Injective indexed := by
  intro fs gs h
  have e := labelledRows_eq Row.indexAlign Prod.fst (fun _ => rfl) h
  exact Option.some.inj ((indexed_recover fs).symm.trans (e ▸ indexed_recover gs))

theorem indexed?_isSome (ps : List (Nat × Nat)) :
    (indexed? ps).isSome ↔ ∀ p ∈ ps, 0 < p.2 := by simp [indexed?, fields?_isSome]

theorem indexed?_eq_some (ps : List (Nat × Nat)) (fs : List Field) :
    indexed? ps = some (indexed fs) ↔ fs.map Field.toPair = ps := by
  simp [indexed?, Option.map_eq_some_iff, indexed_injective.eq_iff, fields?_eq_some]

theorem denseIndexed_recover (ns : List Nat) :
    (labelledRows Row.index (ns.map Field.packed)).map (fun p => p.2.length) = ns := by
  simpa only [labelledRows, List.map_map, Function.comp_def, dense] using dense_sizes ns

/-- No positivity assumption on sizes, even in the set representation. -/
theorem denseIndexed_injective : Function.Injective denseIndexed := by
  intro ns ms h
  have e := labelledRows_eq Row.index id (fun _ => rfl) h
  exact (denseIndexed_recover ns).symm.trans (e ▸ denseIndexed_recover ms)

@[simp] theorem indexed_toDisjoint (fs : List Field) : toDisjoint (indexed fs) = layout fs :=
  SortedDisjoint.ext (by simp [indexed])

theorem denseIndexed_partition (ns : List Nat) : Partition (denseIndexed ns) 0 ns.sum :=
  (dense_partition ns).congr (offsets_withLabels Row.index (ns.map Field.packed)).symm

end Silmaril.OffsetSet.Placement
