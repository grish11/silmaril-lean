module

public import Silmaril.Prelude.OffsetSet.Placement.Thms
public import Silmaril.Prelude.OffsetSet.Named.Thms

/-! # Labelled sets of placed fields -/

@[expose] public section
namespace Silmaril.OffsetSet.Placement

variable {L : Type*}

def labelledRows (label : Row → L) (fs : List Field) : List (Named.Row L) :=
  (place fs).map fun r => (label r, r.span)

@[simp] theorem labelledRows_spans (label : Row → L) (fs : List Field) :
    (labelledRows label fs).map Prod.snd = spans fs := by
  simp [labelledRows, spans, Function.comp_def]

theorem labelledRows_owns (label : Row → L) (fs : List Field) :
    Named.Owns (Named.listRows (labelledRows label fs)) := by
  apply Named.owns_of_separate
  rw [labelledRows_spans, spans, List.pairwise_map]
  exact (place_ordered fs).imp (fun h => Or.inr (Or.inr (Or.inl h)))

/-- Labels need no equality test. Forgetting indices can identify repeated empty rows. -/
def withLabels (label : Row → L) (fs : List Field) : Named.Disjoint L :=
  Named.Disjoint.ofList (labelledRows label fs) (labelledRows_owns label fs)

def Row.indexAlign (r : Row) : Nat × Nat := (r.index, r.align)

/-- Index is the name, requested alignment the tag, and the span carries the size. -/
def indexed (fs : List Field) : Named.Disjoint (Nat × Nat) :=
  withLabels Row.indexAlign fs

def indexed? (ps : List (Nat × Nat)) : Option (Named.Disjoint (Nat × Nat)) :=
  (fields? ps).map indexed

/-- No alignment tag is needed when every field has alignment one. -/
def denseIndexed (ns : List Nat) : Named.Disjoint Nat :=
  withLabels Row.index (ns.map Field.packed)

end Silmaril.OffsetSet.Placement
