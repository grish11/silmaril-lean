module

public import Silmaril.Prelude.OffsetSet.Placement.Defs
public import Silmaril.Prelude.OffsetSet.Thms
import Silmaril.Proofs.Prelude.OffsetSet.Placement.Fields

/-! # Correctness and recovery of ordered placements -/

@[expose] public section
namespace Silmaril.OffsetSet.Placement

universe u

theorem le_alignUp (c : Nat) {a : Nat} (ha : 0 < a) : c ≤ alignUp c a :=
  Proofs.Prelude.OffsetSet.Placement.le_alignUp c ha

theorem dvd_alignUp (c a : Nat) : a ∣ alignUp c a := Nat.dvd_mul_left _ _

/-- No aligned start at or above the cursor is smaller. -/
theorem alignUp_le {c a n : Nat} (ha : 0 < a) (hc : c ≤ n) (hn : a ∣ n) :
    alignUp c a ≤ n := Proofs.Prelude.OffsetSet.Placement.alignUp_le ha hc hn

theorem alignUp_mono {c d a : Nat} (ha : 0 < a) (h : c ≤ d) : alignUp c a ≤ alignUp d a :=
  alignUp_le ha (h.trans (le_alignUp d ha)) (dvd_alignUp d a)

@[simp] theorem alignUp_one (c : Nat) : alignUp c 1 = c := by simp [alignUp]

theorem alignment_pos (fs : List Field) : 0 < alignment fs := by
  induction fs with
  | nil => exact Nat.zero_lt_one
  | cons f _ ih => exact Nat.lcm_pos f.positive ih

theorem alignment_dvd_iff (fs : List Field) (n : Nat) :
    alignment fs ∣ n ↔ ∀ f ∈ fs, f.align ∣ n := by
  induction fs <;> simp_all [alignment, Nat.lcm_dvd_iff]

theorem alignment_pow2 (fs : List Field) (h : ∀ f ∈ fs, ∃ k : Nat, f.align = 2 ^ k) :
    alignment fs = (fs.map Field.align).foldr max 1 :=
  (Proofs.Prelude.OffsetSet.Placement.alignment_pow2 fs h).2

theorem extent_le_endOffset (fs : List Field) (tailPad : Bool) : extent fs ≤ endOffset fs tailPad := by
  cases tailPad
  · exact le_rfl
  · exact le_alignUp _ (alignment_pos fs)

theorem endOffset_aligned (fs : List Field) : ∀ f ∈ fs, f.align ∣ endOffset fs true :=
  (alignment_dvd_iff fs _).mp (dvd_alignUp _ _)

theorem endOffset_le (fs : List Field) {n : Nat} (h : extent fs ≤ n)
    (ha : ∀ f ∈ fs, f.align ∣ n) : endOffset fs true ≤ n :=
  alignUp_le (alignment_pos fs) h ((alignment_dvd_iff fs n).mpr ha)

theorem fields?_eq_some (ps : List (Nat × Nat)) (fs : List Field) :
    fields? ps = some fs ↔ fs.map Field.toPair = ps :=
  Proofs.Prelude.OffsetSet.Placement.fields?_eq_some ps fs

theorem fields?_isSome (ps : List (Nat × Nat)) :
    (fields? ps).isSome ↔ ∀ p ∈ ps, 0 < p.2 :=
  Proofs.Prelude.OffsetSet.Placement.fields?_isSome ps

theorem place?_isSome (ps : List (Nat × Nat)) :
    (place? ps).isSome ↔ ∀ p ∈ ps, 0 < p.2 := by simp [place?, fields?_isSome]

@[simp] theorem place_fields (fs : List Field) : (place fs).map Row.field = fs :=
  Proofs.Prelude.OffsetSet.Placement.fields fs 0 0

theorem place_injective : Function.Injective place :=
  Function.LeftInverse.injective place_fields

theorem place?_recover {ps : List (Nat × Nat)} {rs : List Row} (h : place? ps = some rs) :
    (rs.map Row.field).map Field.toPair = ps := by
  obtain ⟨fs, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [place_fields, (fields?_eq_some ps fs).mp hf]

@[simp] theorem place_length (fs : List Field) : (place fs).length = fs.length := by
  simpa only [List.length_map] using congrArg List.length (place_fields fs)

@[simp] theorem place_indices (fs : List Field) : (place fs).map Row.index = List.range fs.length :=
  (Proofs.Prelude.OffsetSet.Placement.indices fs 0 0).trans List.range_eq_range'.symm

theorem place_spec (fs : List Field) : Placed 0 0 (place fs) (extent fs) :=
  Proofs.Prelude.OffsetSet.Placement.placed fs 0 0

/-- The recurrence fixes both the rows and final cursor uniquely. -/
theorem place_unique {fs : List Field} {rs : List Row} {hi : Nat} (h : Placed 0 0 rs hi)
    (e : rs.map Row.field = fs) : place fs = rs ∧ extent fs = hi := by
  subst fs
  exact Proofs.Prelude.OffsetSet.Placement.reconstruct h

theorem place_ordered (fs : List Field) :
    (place fs).Pairwise (fun r t => r.span.stop ≤ t.span.start) :=
  (Proofs.Prelude.OffsetSet.Placement.ordered (place_spec fs)).1

theorem place_aligned (fs : List Field) (r : Row) (h : r ∈ place fs) : r.align ∣ r.span.start :=
  ((Proofs.Prelude.OffsetSet.Placement.ordered (place_spec fs)).2 r h).2

@[simp] theorem placeLabelled_fields {ι : Type u} (xs : List (ι × Field)) :
    (placeLabelled xs).map (Prod.map id Row.field) = xs := by
  rw [placeLabelled, ← List.zip_map_right, place_fields]
  exact (List.zip_of_prod rfl rfl).symm

theorem placeLabelled_injective {ι : Type u} : Function.Injective (@placeLabelled ι) :=
  Function.LeftInverse.injective placeLabelled_fields

@[simp] theorem spans_sizes (fs : List Field) : (spans fs).map Span.length = fs.map Field.size := by
  simpa only [spans, List.map_map, Function.comp_def, Row.field] using
    congrArg (List.map Field.size) (place_fields fs)

@[simp] theorem dense_sizes (ns : List Nat) : (dense ns).map (fun r => r.span.length) = ns := by
  simpa [dense, spans, List.map_map, Function.comp_def, Field.packed] using spans_sizes (ns.map Field.packed)

theorem dense_injective : Function.Injective dense :=
  Function.LeftInverse.injective dense_sizes

@[simp] theorem pieces_fields (fs : List Field) (tailPad : Bool) :
    (pieces fs tailPad).filterMap Sum.getLeft? = place fs :=
  Proofs.Prelude.OffsetSet.Placement.fillFrom_fields _ _ _

@[simp] theorem pieces_padding (fs : List Field) (tailPad : Bool) :
    (pieces fs tailPad).filterMap Sum.getRight? = padding fs tailPad := rfl

end Silmaril.OffsetSet.Placement
