module

public import Silmaril.Prelude.OffsetSet.Placement.Defs
public import Silmaril.Prelude.OffsetSet.Thms
import Silmaril.Proofs.Prelude.OffsetSet.Placement.Fields
import Silmaril.Proofs.Prelude.OffsetSet.Placement.Padding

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

theorem place_index (fs : List Field) (i : Nat) (h : i < (place fs).length) :
    (place fs)[i].index = i := by
  have e := congrArg (fun ns : List Nat => ns[i]?) (place_indices fs)
  simpa [-place_indices, -place_length, h, show i < fs.length from (place_length fs) ▸ h] using e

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

theorem spans_ordered (fs : List Field) :
    (spans fs).Pairwise (fun s t => s.stop ≤ t.start) :=
  List.pairwise_map.mpr (place_ordered fs)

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
  simpa [dense, spans, List.map_map, Function.comp_def, Field.packed] using
    spans_sizes (ns.map Field.packed)

theorem dense_injective : Function.Injective dense :=
  Function.LeftInverse.injective dense_sizes

@[simp] theorem pieces_fields (fs : List Field) (tailPad : Bool) :
    (pieces fs tailPad).filterMap Sum.getLeft? = place fs :=
  Proofs.Prelude.OffsetSet.Placement.fillFrom_fields _ _ _

@[simp] theorem pieces_padding (fs : List Field) (tailPad : Bool) :
    (pieces fs tailPad).filterMap Sum.getRight? = padding fs tailPad := rfl

section Padding

variable (fs : List Field) (tailPad : Bool)

theorem pieces_ordered :
    (pieces fs tailPad).Pairwise (fun p q => p.span.stop ≤ q.span.start) :=
  (Proofs.Prelude.OffsetSet.Placement.certificate fs tailPad (extent_le_endOffset fs tailPad)).2

/-- The owner includes the position and alignment or the padding tag. -/
theorem pieces_owner {p q : Piece} {i : Nat} (hp : p ∈ pieces fs tailPad)
    (hq : q ∈ pieces fs tailPad) (ip : i ∈ bytes p.span) (iq : i ∈ bytes q.span) : p = q :=
  Proofs.Prelude.OffsetSet.Placement.owner (pieces_ordered fs tailPad) hp hq ip iq

theorem filled_check : checkPartition (filled fs tailPad) 0 (endOffset fs tailPad) = true :=
  (Proofs.Prelude.OffsetSet.Placement.certificate fs tailPad (extent_le_endOffset fs tailPad)).1

theorem filled_partition : Partition (filled fs tailPad) 0 (endOffset fs tailPad) :=
  partition_of_check (filled_check fs tailPad)

theorem filled_fits : Fits (filled fs tailPad) 0 (endOffset fs tailPad) :=
  fits_of_check (filled_check fs tailPad)

/-- Packing the filled lengths reproduces every span in order, including padding and markers. -/
theorem dense_filled :
    (dense ((filled fs tailPad).map Span.length)).map Row.span = filled fs tailPad :=
  Proofs.Prelude.OffsetSet.Placement.dense_filled fs tailPad (extent_le_endOffset fs tailPad)

theorem pieces_tail :
    pieces fs true = pieces fs false ++ gap (extent fs) (endOffset fs true) :=
  Proofs.Prelude.OffsetSet.Placement.fill_tail (place_spec fs)

theorem padding_tail :
    padding fs true = padding fs false ++
      (gap (extent fs) (endOffset fs true)).filterMap Sum.getRight? := by
  rw [padding, pieces_tail, List.filterMap_append]; rfl

theorem filled_offsets :
    offsets (filled fs tailPad) = offsets (spans fs) ∪ offsets (padding fs tailPad) := by
  simpa only [filled, spans, pieces_fields, pieces_padding] using
    Proofs.Prelude.OffsetSet.Placement.union_spans (pieces fs tailPad)

theorem fields_padding_disjoint : Disjoint (covered (spans fs)) (covered (padding fs tailPad)) := by
  simpa only [spans, pieces_fields, pieces_padding] using
    Proofs.Prelude.OffsetSet.Placement.separate (pieces fs tailPad) (pieces_ordered fs tailPad)

/-- Within the chosen extent, exactly the bytes outside the fields are padding. -/
theorem covered_padding :
    covered (padding fs tailPad) = Set.Ico 0 (endOffset fs tailPad) \ covered (spans fs) :=
  Proofs.Prelude.OffsetSet.Placement.complement (filled_offsets fs tailPad)
    (filled_partition fs tailPad) (fields_padding_disjoint fs tailPad)

theorem padding_positive : Positive (padding fs tailPad) :=
  ⟨fun s h => Proofs.Prelude.OffsetSet.Placement.padding_pos
    ((Proofs.Prelude.OffsetSet.Placement.mem_right (pieces fs tailPad) s).mpr h)⟩

theorem padding_disjoint : PairwiseDisjoint (padding fs tailPad) :=
  ⟨fun hs ht => (filled_partition fs tailPad).disjoint.unique
    ((filled_offsets fs tailPad).symm ▸ Or.inr hs) ((filled_offsets fs tailPad).symm ▸ Or.inr ht)⟩

theorem spans_disjoint : PairwiseDisjoint (spans fs) :=
  ⟨fun hs ht => (filled_partition fs false).disjoint.unique
    ((filled_offsets fs false).symm ▸ Or.inl hs) ((filled_offsets fs false).symm ▸ Or.inl ht)⟩

theorem spans_fits : Fits (spans fs) 0 (extent fs) :=
  ⟨Nat.zero_le _, fun s h => (filled_fits fs false).within s
    ((filled_offsets fs false).symm ▸ Or.inl h)⟩

/-- The unlabelled set deliberately forgets multiplicities and alignment tags. -/
def layout : SortedDisjoint := SortedDisjoint.ofDisjoint (spans fs) (spans_disjoint fs)

def filledLayout : SortedDisjoint :=
  SortedDisjoint.ofCheck (filled fs tailPad) 0 (endOffset fs tailPad) (filled_check fs tailPad)

@[simp] theorem offsets_layout : offsets (layout fs) = offsets (spans fs) :=
  offsets_normalize _

@[simp] theorem offsets_filledLayout : offsets (filledLayout fs tailPad) = offsets (filled fs tailPad) :=
  offsets_ofCheck _ _ _ _

theorem filledLayout_partition : Partition (filledLayout fs tailPad) 0 (endOffset fs tailPad) :=
  (filled_partition fs tailPad).congr (offsets_filledLayout fs tailPad).symm

theorem filledLayout_fits : Fits (filledLayout fs tailPad) 0 (endOffset fs tailPad) :=
  (filled_fits fs tailPad).congr (offsets_filledLayout fs tailPad).symm

end Padding

section Dense

variable (ns : List Nat) (tailPad : Bool)

@[simp] theorem alignment_packed : alignment (ns.map Field.packed) = 1 := by
  induction ns <;> simp_all [alignment, Field.packed]

@[simp] theorem extent_packed : extent (ns.map Field.packed) = ns.sum := by
  simpa [extent] using Proofs.Prelude.OffsetSet.Placement.dense_extent ns 0

@[simp] theorem endOffset_packed : endOffset (ns.map Field.packed) tailPad = ns.sum := by
  simp [endOffset]

theorem pieces_packed : pieces (ns.map Field.packed) tailPad = (dense ns).map Sum.inl := by
  simpa [pieces, dense, place] using Proofs.Prelude.OffsetSet.Placement.dense_fill ns 0 0

@[simp] theorem padding_packed : padding (ns.map Field.packed) tailPad = [] := by
  simp [padding, pieces_packed, List.filterMap_map, Function.comp_def]

theorem filled_packed : filled (ns.map Field.packed) tailPad = (dense ns).map Row.span := by
  simp [filled, pieces_packed, List.map_map, Function.comp_def, Piece.span]

theorem dense_partition : Partition ((dense ns).map Row.span) 0 ns.sum := by
  simpa [filled_packed] using filled_partition (ns.map Field.packed) false

theorem compact_partition (fs : List Field) :
    Partition ((compact fs).map Row.span) 0 (fs.map Field.size).sum :=
  dense_partition _

end Dense

/-- Positive fields advance the cursor strictly. Normalization preserves their order. -/
theorem spans_sorted (fs : List Field) (h : ∀ n ∈ fs.map Field.size, 0 < n) :
    (spans fs).Pairwise lt := by
  rw [← spans_sizes] at h
  exact (spans_ordered fs).imp_of_mem fun hs _ e =>
    Or.inl ((Nat.lt_add_of_pos_right (h _ (List.mem_map_of_mem hs))).trans_le e)

def denseLayout (ns : List Nat) : SortedDisjoint := layout (ns.map Field.packed)

/-- For positive sizes, even the canonical unlabelled set recovers the dense input. -/
theorem denseLayout_sizes (ns : List Nat) (h : ∀ n ∈ ns, 0 < n) :
    (toSorted (denseLayout ns)).spans.map Span.length = ns := by
  have e : (ns.map Field.packed).map Field.size = ns := by simp [Function.comp_def, Field.packed]
  have ord := spans_sorted (ns.map Field.packed) (by rw [e]; exact h)
  rw [denseLayout, spans_eq_of_sorted ord (offsets_layout _), spans_sizes, e]

theorem denseLayout_injective_of_pos {ns ms : List Nat} (hn : ∀ n ∈ ns, 0 < n)
    (hm : ∀ m ∈ ms, 0 < m) (h : denseLayout ns = denseLayout ms) : ns = ms := by
  rw [← denseLayout_sizes ns hn, h, denseLayout_sizes ms hm]

/-- Both requests put the same one-byte field at offset zero. -/
theorem layout_align_collision :
    layout [Field.packed 1] = layout [⟨1, 2, by decide⟩] := by
  apply SortedDisjoint.ext
  rw [offsets_layout, offsets_layout]; rfl

theorem layout_not_injective : ¬ Function.Injective layout := by
  intro h
  exact (by decide : [Field.packed 1] ≠ [⟨1, 2, by decide⟩]) (h layout_align_collision)

theorem denseLayout_empty_collision : denseLayout [0] = denseLayout [0, 0] := by
  apply SortedDisjoint.ext
  simp only [denseLayout, offsets_layout]
  exact Set.ext fun s => by change s ∈ [Span.mk 0 0] ↔ s ∈ [Span.mk 0 0, Span.mk 0 0]; simp

theorem denseLayout_not_injective : ¬ Function.Injective denseLayout := by
  intro h
  exact (by decide : [0] ≠ [0, 0]) (h denseLayout_empty_collision)

end Silmaril.OffsetSet.Placement
