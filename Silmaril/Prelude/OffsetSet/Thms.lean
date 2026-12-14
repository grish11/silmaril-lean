module

public import Silmaril.Prelude.OffsetSet.Defs

/-! Canonical interpretations, byte and endpoint laws, and partition certificates. -/

@[expose] public section

namespace Silmaril

@[simp] theorem Span.ofPair_toPair (s : Span) : Span.ofPair s.toPair = s := rfl

@[simp] theorem Span.toPair_ofPair (p : Nat × Nat) : (Span.ofPair p).toPair = p := rfl

namespace OffsetSet

variable {α β : Type*}

@[simp] theorem mem_offsets_list (xs : List Span) (s : Span) : s ∈ offsets xs ↔ s ∈ xs :=
  Iff.rfl

@[simp] theorem mem_offsets_finset (xs : Finset Span) (s : Span) : s ∈ offsets xs ↔ s ∈ xs :=
  Iff.rfl

@[simp] theorem mem_offsets_pairs (ps : List (Nat × Nat)) (s : Span) :
    s ∈ offsets ps ↔ s.toPair ∈ ps := by
  change s ∈ ps.map Span.ofPair ↔ _
  simp only [List.mem_map, show ∀ p, Span.ofPair p = s ↔ p = s.toPair from
    fun p => Span.pairEquiv.symm_apply_eq, exists_eq_right]

@[simp] theorem mem_offsets_pairFinset (ps : Finset (Nat × Nat)) (s : Span) :
    s ∈ offsets ps ↔ s.toPair ∈ ps := by
  change s ∈ ps.image Span.ofPair ↔ _
  simp only [Finset.mem_image, show ∀ p, Span.ofPair p = s ↔ p = s.toPair from
    fun p => Span.pairEquiv.symm_apply_eq, exists_eq_right]

@[simp] theorem offsets_normalize (xs : List Span) : offsets (normalize xs) = offsets xs :=
  offsets_toSorted xs

@[simp] theorem offsets_ofFinset (xs : Finset Span) : offsets (ofFinset xs) = offsets xs :=
  offsets_toSorted xs

@[simp] theorem mem_toFinset [HasFiniteOffsets α] (x : α) (s : Span) :
    s ∈ toFinset x ↔ s ∈ offsets x :=
  List.mem_toFinset.trans (HasFiniteOffsets.spec x s)

theorem Sorted.nodup (x : Sorted) : x.spans.Nodup :=
  x.sorted.imp (by unfold lt; grind)

@[simp] theorem normalize_spans (x : Sorted) : normalize x.spans = x := by
  have h := (List.toFinset_sort le x.nodup).2 (x.sorted.imp fun h => Or.inl h)
  cases x
  simp only [normalize, ofFinset, h]

@[ext] theorem Sorted.ext {x y : Sorted} (h : offsets x = offsets y) : x = y := by
  have e : toFinset x = toFinset y := Finset.ext fun s => by simp [h]
  exact (normalize_spans x).symm.trans ((congrArg ofFinset e).trans (normalize_spans y))

@[ext] theorem SortedDisjoint.ext {x y : SortedDisjoint} (h : offsets x = offsets y) : x = y := by
  have e : x.layout = y.layout := Sorted.ext h
  cases x; cases y; cases e; rfl

theorem toSorted_eq_iff [HasFiniteOffsets α] [HasFiniteOffsets β] (x : α) (y : β) :
    toSorted x = toSorted y ↔ offsets x = offsets y := by
  rw [← offsets_toSorted x, ← offsets_toSorted y]
  exact ⟨congrArg offsets, Sorted.ext⟩

theorem toDisjoint_eq_iff [HasDisjointOffsets α] [HasDisjointOffsets β] (x : α) (y : β) :
    toDisjoint x = toDisjoint y ↔ offsets x = offsets y := by
  rw [← offsets_toDisjoint x, ← offsets_toDisjoint y]
  exact ⟨congrArg offsets, SortedDisjoint.ext⟩

end OffsetSet
end Silmaril
