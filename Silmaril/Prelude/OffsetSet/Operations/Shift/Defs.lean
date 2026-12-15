module

public import Silmaril.Prelude.OffsetSet.Thms

/-! Translation moves the start of each field and preserves its size. -/

@[expose] public section

namespace Silmaril.OffsetSet.Operations

variable {α : Type*}

def shiftSpan (d : Nat) (s : Span) : Span := ⟨d + s.start, s.length⟩

def shift [HasOffsets α] (d : Nat) (x : α) : Set Span := shiftSpan d '' offsets x

@[simp] theorem lt_shiftSpan (d : Nat) (s t : Span) :
    lt (shiftSpan d s) (shiftSpan d t) ↔ lt s t := by simp [lt, shiftSpan]

/-- Translation preserves strict lexicographic order, so no second sort is needed. -/
def shiftFinite [HasFiniteOffsets α] (d : Nat) (x : α) : Sorted where
  spans := (toSorted x).spans.map (shiftSpan d)
  sorted := (toSorted x).sorted.map _ (fun s t => (lt_shiftSpan d s t).mpr)

@[simp] theorem offsets_shiftFinite [HasFiniteOffsets α] (d : Nat) (x : α) :
    offsets (shiftFinite d x) = shift d x := by
  ext s
  change s ∈ (toSorted x).spans.map (shiftSpan d) ↔ _
  simp only [List.mem_map, HasFiniteOffsets.spec, shift, Set.mem_image]

/-- Move a finite layout back by d. Reject any underflow, even at an empty marker. -/
def rebase? [HasFiniteOffsets α] (d : Nat) (x : α) : Option Sorted :=
  let xs := (toSorted x).spans
  if xs.all (fun s => decide (d ≤ s.start)) then
    some (normalize (xs.map fun s => ⟨s.start - d, s.length⟩))
  else none

@[simp] theorem shiftSpan_zero (s : Span) : shiftSpan 0 s = s := by simp [shiftSpan]

@[simp] theorem shiftSpan_add (a b : Nat) (s : Span) :
    shiftSpan a (shiftSpan b s) = shiftSpan (a + b) s := by simp [shiftSpan, Nat.add_assoc]

theorem shiftSpan_injective (d : Nat) : Function.Injective (shiftSpan d) := by
  rintro ⟨a, b⟩ ⟨c, e⟩
  simp [shiftSpan]

@[simp] theorem stop_shiftSpan (d : Nat) (s : Span) :
    (shiftSpan d s).stop = d + s.stop := Nat.add_assoc _ _ _

end Silmaril.OffsetSet.Operations
