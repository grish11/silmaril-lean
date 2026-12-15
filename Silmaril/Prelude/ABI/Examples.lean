module

import Silmaril.Prelude.ABI.Packed.Thms
meta import Silmaril.Prelude.ABI.Packed.Defs

/-! # Consumer checks for profile selection, coincident markers and padding -/

namespace Silmaril.ABI.Examples

open OffsetSet

inductive Code where
  | flag | marker | slot | alias
  deriving DecidableEq, Repr

-- The flag is byte-aligned. The other codes use a profile-dependent alignment.
instance (wide : Bool) : Aligned wide Code where
  size t := if t = .marker then 0 else 1
  alignment t := if t = .flag then 1 else if wide then 3 else 1
  positive _ := by split <;> (try split) <;> decide

example : SameSize true Code.slot false Code.slot := rfl
example : ¬SameLayout true Code.slot false Code.slot := by decide +kernel
example : SameLayout true Code.slot true Code.alias := by decide +kernel

def input : List (Option String × Code) :=
  [(some "x", .flag), (none, .marker), (none, .marker), (some "x", .slot)]

def p := naturalNamed true input

example : p.spans = [⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 1⟩] := by decide +kernel
example : p.padding false = [⟨1, 2⟩] ∧ p.padding true = [⟨1, 2⟩, ⟨4, 2⟩] := by decide +kernel
example : p.fieldRows.map (fun x => x.1.1) = [(0, 1), (1, 3), (2, 3), (3, 3)] := by decide +kernel
example : ((p.pieces true).filterMap Sum.getLeft?).map Prod.fst = input := by
  simp [p, naturalNamed]

-- An anonymous field and anonymous padding have different tags.
example : optionalLabel id (.inl ((1, 3), (none, Code.marker)) : FieldLabel (Option String × Code) ⊕ Unit)
    = (none, .inl ((1, 3), Code.marker)) := rfl
example : optionalLabel id (.inr () : FieldLabel (Option String × Code) ⊕ Unit) = (none, .inr ()) := rfl
example : Partition (p.filledNamed true Span.length id) 0 6 := p.filledNamed_partition true Span.length id
example : (p.filledNamed true Span.length id).relabel restoreLabel = p.filledSet true Span.length :=
  p.filledNamed_recover true Span.length
example : (p.packed true Span.length).fieldSet.relabel Prod.snd = p.filledSet true Span.length :=
  p.packed_relabel true Span.length
example : Partition (p.packed false (fun _ => ())) 0 4 :=
  p.packed_partition false (fun _ => ())
example : PairwiseDisjoint p := inferInstance
example : p.fieldSet.relabel Prod.fst = Placement.indexed p.fields := p.fieldSet_indexed

example : (natural true [Code.slot]).SameGeometry (natural true [Code.alias]) :=
  natural_agree (.cons (by decide +kernel) .nil)

example : (naturalNamed true [("x", Code.slot)]).SameGeometry
    (naturalNamed true [(none (α := Nat), Code.alias)]) :=
  naturalNamed_agree (.cons (by decide +kernel) .nil)

example : (natural true [Code.slot]).fieldSet ≠ (natural true [Code.alias]).fieldSet := by
  intro h
  have := Plan.ofFn_injective (field true) (Plan.fieldSet_injective h)
  cases this

-- No alignment capability is required for dense placement.
example : (dense (fun n : Nat => n) [1, 0, 2]).spans = [⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 2⟩] := by decide +kernel
example : (natural true ([] : List Code)).filled true = [] := by decide +kernel

def other : LayoutFn Unit := ⟨fun _ => (1, 3), fun _ => by decide⟩

instance : PreservesLayout other true (fun _ : Unit => Code.slot) :=
  PreservesLayout.of_sameLayout (fun _ => rfl)

example (xs : List Unit) :
    (natural other xs).filled true = (natural true (xs.map (fun _ => Code.slot))).filled true :=
  (natural_map (a := other) (b := true) (fun _ => Code.slot) xs).filled true

-- Run the calculator on repeated names, two zero-width markers and
-- non-power-of-two alignment. No padding is inferred for the dense plan.
private meta def profile : LayoutFn Nat := ⟨fun n => (n, 3), fun _ => by simp⟩
private meta def sample := naturalNamed profile [("x", 1), ("x", 0), ("x", 0), ("y", 2)]

#guard sample.endOffset true == 6
#guard sample.padding true == [⟨1, 2⟩, ⟨5, 1⟩]
#guard (sample.packed true Span.length).spans == sample.filled true
#guard (sample.packed true Span.length).tags ==
  [.inl ((0, 3), ("x", 1)), .inr 2, .inl ((1, 3), ("x", 0)),
   .inl ((2, 3), ("x", 0)), .inl ((3, 3), ("y", 2)), .inr 1]
#guard (dense profile [1, 0, 0, 2]).padding true == []

end Silmaril.ABI.Examples
