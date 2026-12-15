module

public import Silmaril.Prelude.OffsetSet.Thms

/-! Structural operations compare entire spans. Geometric intersection clips
each pair of fields and keeps only nonempty results. -/

@[expose] public section

namespace Silmaril.OffsetSet.Operations

variable {α β : Type*}

/-- Overlay with no precedence or splitting. Identical rows collapse. -/
def union [HasOffsets α] [HasOffsets β] (x : α) (y : β) := offsets x ∪ offsets y

abbrev overlay := @union

def inter [HasOffsets α] [HasOffsets β] (x : α) (y : β) := offsets x ∩ offsets y

def unionFinite [HasFiniteOffsets α] [HasFiniteOffsets β] (x : α) (y : β) : Sorted :=
  ofFinset (toFinset x ∪ toFinset y)

abbrev overlayFinite := @unionFinite

def interFinite [HasFiniteOffsets α] [HasFiniteOffsets β] (x : α) (y : β) : Sorted :=
  ofFinset (toFinset x ∩ toFinset y)

/-- A common row can occur on both sides of a structural union. -/
def Compatible [HasOffsets α] [HasOffsets β] (x : α) (y : β) : Prop :=
  ∀ s ∈ offsets x, ∀ t ∈ offsets y, s ≠ t → Disjoint (bytes s) (bytes t)

instance [HasFiniteOffsets α] [HasFiniteOffsets β] (x : α) (y : β) :
    Decidable (Compatible x y) :=
  decidable_of_iff (∀ s ∈ (toSorted x).spans, ∀ t ∈ (toSorted y).spans,
    s ≠ t → Disjoint (bytes s) (bytes t)) (by simp only [Compatible, HasFiniteOffsets.spec])

/-- The intersection of two byte intervals. If there is no shared byte,
this has length zero and contributes no row to `geometricInter`. -/
def clip (s t : Span) : Span :=
  let start := max s.start t.start
  ⟨start, min s.stop t.stop - start⟩

def geometricInter [HasOffsets α] [HasOffsets β] (x : α) (y : β) : Set Span :=
  {u | 0 < u.length ∧ ∃ s ∈ offsets x, ∃ t ∈ offsets y, clip s t = u}

def geometricInterFinite [HasFiniteOffsets α] [HasFiniteOffsets β] (x : α) (y : β) : Sorted :=
  let pieces := (toSorted x).spans.flatMap fun s => (toSorted y).spans.map (clip s)
  normalize (pieces.filter fun u => 0 < u.length)

@[simp] theorem bytes_clip (s t : Span) : bytes (clip s t) = bytes s ∩ bytes t := by
  ext i
  simp only [Set.mem_inter_iff, bytes, Set.mem_Ico, clip, Span.stop]
  omega

end Silmaril.OffsetSet.Operations
