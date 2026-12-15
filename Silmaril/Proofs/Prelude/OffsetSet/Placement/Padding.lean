module

public import Silmaril.Prelude.OffsetSet.Thms
public import Silmaril.Prelude.OffsetSet.Placement.Defs
import Silmaril.Proofs.Prelude.OffsetSet.Placement.Fields

public section
namespace Silmaril.Proofs.Prelude.OffsetSet.Placement

open Silmaril.OffsetSet Silmaril.OffsetSet.Placement

/-- Unlike `contiguous`, this invariant anchors the empty spans at the cursor too. -/
private def Chain (lo hi : Nat) : List Span → Prop
  | [] => lo = hi
  | s :: xs => s.start = lo ∧ Chain s.stop hi xs

private theorem prependGap {lo mid hi : Nat} {xs : List Span}
    (h : lo ≤ mid) (ht : Chain mid hi xs) :
    Chain lo hi ((gap lo mid).map Piece.span ++ xs) := by
  rcases h.eq_or_lt with rfl | h
  · simpa [gap]
  · simpa [gap, h, Chain, Piece.span, Span.stop, Nat.add_sub_of_le h.le]

private theorem fill_chain {rs : List Row} {i c last hi : Nat}
    (h : Placed i c rs last) (he : last ≤ hi) :
    Chain c hi ((fillFrom c hi rs).map Piece.span) := by
  induction rs generalizing i c with
  | nil =>
    change c = last at h
    simpa [fillFrom] using prependGap (xs := []) (h ▸ he) (hi := hi) rfl
  | cons r rs ih =>
    simp only [fillFrom, List.map_append, List.map_cons]
    exact prependGap (h.2.1 ▸ le_alignUp c r.positive) ⟨rfl, ih h.2.2⟩

private theorem chain_spec {xs : List Span} {c hi : Nat} (h : Chain c hi xs) :
    c ≤ hi ∧ (∀ s ∈ xs, c ≤ s.start ∧ s.stop ≤ hi) ∧
      xs.Pairwise (fun s t => s.stop ≤ t.start) ∧ contiguous xs c hi := by
  induction xs generalizing c with
  | nil => cases h; simp [contiguous]
  | cons s xs ih =>
    obtain ⟨rfl, ht⟩ := h
    obtain ⟨le, bounds, ord, hc⟩ := ih ht
    have hs : s.start ≤ s.stop := Nat.le_add_right ..
    refine ⟨hs.trans le, ?_, List.pairwise_cons.mpr ⟨fun t h => (bounds t h).1, ord⟩, ?_⟩
    · intro t h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨le_rfl, le⟩
      · exact ⟨hs.trans (bounds t h).1, (bounds t h).2⟩
    · by_cases hz : s.length = 0
      · simpa [contiguous, Span.stop, hz] using hc
      · simp [contiguous, hz, hc]

theorem certificate (fs : List Field) (t : Bool) (he : extent fs ≤ endOffset fs t) :
    checkPartition (filled fs t) 0 (endOffset fs t) ∧
      (pieces fs t).Pairwise (fun p q => p.span.stop ≤ q.span.start) := by
  obtain ⟨_, bounds, ord, hc⟩ := chain_spec (fill_chain (placed fs 0 0) he)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨hc, List.all_eq_true.mpr fun s h => decide_eq_true (bounds s h)⟩,
    List.pairwise_map.mp ord⟩

theorem fill_tail {rs : List Row} {i c last hi : Nat} (h : Placed i c rs last) :
    fillFrom c hi rs = fillFrom c last rs ++ gap last hi := by
  induction rs generalizing i c with
  | nil => cases h; simp [fillFrom, gap]
  | cons r rs ih => simp [fillFrom, ih h.2.2, List.append_assoc]

theorem gap_pos {s : Span} {lo hi : Nat} (h : .inr s ∈ gap lo hi) : 0 < s.length := by
  unfold gap at h
  split at h <;> simp_all
  omega

theorem padding_pos {s : Span} {rs : List Row} {c hi : Nat}
    (h : .inr s ∈ fillFrom c hi rs) : 0 < s.length := by
  induction rs generalizing c with
  | nil => exact gap_pos h
  | cons r rs ih =>
    rcases List.mem_append.mp h with h | h
    · exact gap_pos h
    · exact ih ((List.mem_cons.mp h).resolve_left (by simp))

/-- Separation implies uniqueness of the entire entry, including metadata. -/
theorem owner {α : Type*} {xs : List α} {span : α → Span}
    (h : xs.Pairwise (fun r t => (span r).stop ≤ (span t).start))
    {a b : α} {i : Nat} (ha : a ∈ xs) (hb : b ∈ xs)
    (ia : i ∈ bytes (span a)) (ib : i ∈ bytes (span b)) : a = b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
  simp only [bytes, Set.mem_Ico] at ia ib
  rcases lt_trichotomy j k with lt | rfl | gt
  · have := List.pairwise_iff_getElem.mp h j k hj hk lt
    omega
  · rfl
  · have := List.pairwise_iff_getElem.mp h k j hk hj gt
    omega

theorem mem_left (xs : List Piece) (r : Row) :
    .inl r ∈ xs ↔ r ∈ xs.filterMap Sum.getLeft? := by
  simp [List.mem_filterMap]

theorem mem_right (xs : List Piece) (s : Span) :
    .inr s ∈ xs ↔ s ∈ xs.filterMap Sum.getRight? := by
  simp [List.mem_filterMap]

theorem union_spans (xs : List Piece) :
    offsets (xs.map Piece.span) =
      offsets ((xs.filterMap Sum.getLeft?).map Row.span) ∪ offsets (xs.filterMap Sum.getRight?) := by
  ext s
  simp only [mem_offsets_list, Set.mem_union, List.mem_map, ← mem_left, ← mem_right]
  constructor
  · rintro ⟨r | t, h, rfl⟩
    · exact Or.inl ⟨r, h, rfl⟩
    · exact Or.inr h
  · rintro (⟨r, h, rfl⟩ | h)
    · exact ⟨.inl r, h, rfl⟩
    · exact ⟨.inr s, h, rfl⟩

theorem separate (xs : List Piece) (h : xs.Pairwise (fun p q => p.span.stop ≤ q.span.start)) :
    Disjoint (covered ((xs.filterMap Sum.getLeft?).map Row.span))
      (covered (xs.filterMap Sum.getRight?)) := by
  apply Set.disjoint_left.mpr
  rintro i ⟨s, hs, hsi⟩ ⟨t, ht, hti⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  have e := owner h ((mem_left xs r).mpr hr) ((mem_right xs t).mpr ht) hsi hti
  cases e

theorem complement {fs ps xs : List Span} {hi : Nat}
    (e : offsets xs = offsets fs ∪ offsets ps)
    (h : Partition xs 0 hi) (hd : Disjoint (covered fs) (covered ps)) :
    covered ps = Set.Ico 0 hi \ covered fs := by
  ext i
  constructor
  · intro hp
    obtain ⟨s, hs, hi⟩ := hp
    exact ⟨h.subset ⟨s, e.symm ▸ Or.inr hs, hi⟩,
      fun hf => Set.disjoint_left.mp hd hf ⟨s, hs, hi⟩⟩
  · rintro ⟨hi, hf⟩
    obtain ⟨s, hs, hb⟩ := h.covers hi
    rcases e ▸ hs with hs | hs
    · exact (hf ⟨s, hs, hb⟩).elim
    · exact ⟨s, hs, hb⟩

private theorem dense_chain {xs : List Span} {c hi : Nat} (h : Chain c hi xs) (i : Nat) :
    (placeFrom i c ((xs.map Span.length).map Field.packed)).map Row.span = xs := by
  induction xs generalizing c i with
  | nil => rfl
  | cons s xs ih =>
    obtain ⟨rfl, ht⟩ := h
    simp only [List.map_cons, placeFrom, Field.packed, Field.at, alignUp,
      Nat.add_sub_cancel, Nat.div_one, Nat.mul_one]
    exact congrArg (s :: ·) (ih ht (i + 1))

theorem dense_filled (fs : List Field) (t : Bool) (he : extent fs ≤ endOffset fs t) :
    (dense ((filled fs t).map Span.length)).map Row.span = filled fs t :=
  dense_chain (fill_chain (placed fs 0 0) he) 0

theorem dense_extent (ns : List Nat) (c : Nat) :
    extentFrom c (ns.map Field.packed) = c + ns.sum := by
  induction ns generalizing c with
  | nil => simp [extentFrom]
  | cons n ns ih => simp [extentFrom, alignUp, Field.packed, ih, Nat.add_assoc]

theorem dense_fill (ns : List Nat) (i c : Nat) :
    fillFrom c (c + ns.sum) (placeFrom i c (ns.map Field.packed)) =
      (placeFrom i c (ns.map Field.packed)).map Sum.inl := by
  induction ns generalizing i c with
  | nil => simp [placeFrom, fillFrom, gap]
  | cons n ns ih =>
    simp [placeFrom, Field.at, Field.packed, fillFrom, gap, alignUp, Span.stop,
      ← Nat.add_assoc, ih]

end Silmaril.Proofs.Prelude.OffsetSet.Placement
