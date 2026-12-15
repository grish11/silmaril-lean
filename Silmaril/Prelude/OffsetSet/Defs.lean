module

public import Silmaril.Prelude.Span.Defs
public import Mathlib.Data.Finset.Sort

/-!
# Sets of offsets and sizes

Membership remembers the entire span, including zero-width markers. Byte coverage forgets
the markers. Every bounded predicate requires ordered endpoints, even for empty layouts.
-/

@[expose] public section

namespace Silmaril

def Span.toPair (s : Span) : Nat × Nat := (s.start, s.length)

def Span.ofPair (p : Nat × Nat) : Span := ⟨p.1, p.2⟩

def Span.pairEquiv : Span ≃ Nat × Nat :=
  ⟨Span.toPair, Span.ofPair, fun _ => rfl, fun _ => rfl⟩

namespace OffsetSet

/-- An interpretation may have infinitely many members. -/
class HasOffsets (α : Type*) where
  offsets : α → Set Span

export HasOffsets (offsets)

instance : HasOffsets (Set Span) := ⟨id⟩
instance : HasOffsets (Set (Nat × Nat)) := ⟨fun ps => {s | s.toPair ∈ ps}⟩

/-- Strict lexicographic order. Equal starts may have different sizes. -/
def lt (a b : Span) : Prop :=
  a.start < b.start ∨ a.start = b.start ∧ a.length < b.length

instance : DecidableRel lt := fun _ _ => by unfold lt; infer_instance

def le (a b : Span) : Prop := lt a b ∨ a = b

instance : DecidableRel le := fun _ _ => by unfold le; infer_instance
instance : IsTrans Span le := ⟨by unfold le lt; grind⟩
instance : Std.Antisymm le := ⟨by unfold le lt; grind⟩
instance : Std.Total le := ⟨by rintro ⟨a, b⟩ ⟨c, d⟩; unfold le lt; grind⟩

/-- Canonical finite set. Strict ordering rules out duplicates without requiring unique keys. -/
structure Sorted where
  spans : List Span
  sorted : spans.Pairwise lt
  deriving DecidableEq

def ofFinset (xs : Finset Span) : Sorted where
  spans := xs.sort le
  sorted := (xs.pairwise_sort le).and (xs.sort_nodup le) |>.imp
    (fun h => h.1.resolve_right h.2)

def normalize (xs : List Span) : Sorted := ofFinset xs.toFinset

/-- The executable enumeration agrees exactly with the set interpretation. -/
class HasFiniteOffsets (α : Type*) extends HasOffsets α where
  toSorted : α → Sorted
  spec : ∀ x s, s ∈ (toSorted x).spans ↔ s ∈ offsets x

export HasFiniteOffsets (toSorted)

variable {α : Type*}

instance : HasFiniteOffsets Sorted where
  offsets x := {s | s ∈ x.spans}
  toSorted := id
  spec _ _ := Iff.rfl

/-- Interpret a carrier directly by a canonical layout. -/
@[instance_reducible] def HasFiniteOffsets.ofFn (f : α → Sorted) : HasFiniteOffsets α where
  offsets x := offsets (f x)
  toSorted := f
  spec _ _ := Iff.rfl

instance : HasFiniteOffsets (Finset Span) where
  offsets xs := ↑xs
  toSorted := ofFinset
  spec _ _ := Finset.mem_sort le

instance : HasFiniteOffsets (List Span) where
  offsets xs := {s | s ∈ xs}
  toSorted := normalize
  spec _ _ := (Finset.mem_sort le).trans List.mem_toFinset

instance : HasFiniteOffsets (List (Nat × Nat)) where
  offsets ps := offsets (ps.map Span.ofPair)
  toSorted ps := normalize (ps.map Span.ofPair)
  spec ps s := HasFiniteOffsets.spec (ps.map Span.ofPair) s

instance : HasFiniteOffsets (Finset (Nat × Nat)) where
  offsets ps := offsets (ps.image Span.ofPair)
  toSorted ps := ofFinset (ps.image Span.ofPair)
  spec ps s := HasFiniteOffsets.spec (ps.image Span.ofPair) s

def toFinset [HasFiniteOffsets α] (x : α) : Finset Span := (toSorted x).spans.toFinset

def bytes (s : Span) : Set Nat := Set.Ico s.start s.stop

section Predicates
variable [HasOffsets α] (x : α)

def covered : Set Nat := {i | ∃ s ∈ offsets x, i ∈ bytes s}

class RightUnique : Prop where
  unique : ∀ {s t}, s ∈ offsets x → t ∈ offsets x → s.start = t.start → s = t

class Positive : Prop where
  pos : ∀ s ∈ offsets x, 0 < s.length

/-- Distinct members share no byte. An empty marker can lie inside another field. -/
class PairwiseDisjoint : Prop where
  unique : ∀ {s t i}, s ∈ offsets x → t ∈ offsets x → i ∈ bytes s → i ∈ bytes t → s = t

variable (lo hi : Nat)

/-- Only the union of bytes is bounded. -/
class BytesWithin : Prop where
  valid : lo ≤ hi
  subset : covered x ⊆ Set.Ico lo hi

/-- Anchor both endpoints, including the position of every empty marker. -/
class Fits : Prop where
  valid : lo ≤ hi
  within : ∀ s ∈ offsets x, s.Within ⟨lo, hi - lo⟩

/-- Starts lie between the two boundaries, inclusive. -/
class StartsWithin : Prop where
  valid : lo ≤ hi
  bounds : ∀ s ∈ offsets x, s.start ∈ Set.Icc lo hi

/-- Starts lie strictly before the exclusive end. -/
class OffsetsWithin : Prop where
  valid : lo ≤ hi
  bounds : ∀ s ∈ offsets x, s.start ∈ Set.Ico lo hi

class Covers : Prop where
  valid : lo ≤ hi
  covers : Set.Ico lo hi ⊆ covered x

/-- One member covers every byte. An empty target still requires a member. -/
class CoversByOne : Prop where
  valid : lo ≤ hi
  witness : ∃ s ∈ offsets x, Set.Ico lo hi ⊆ bytes s

/-- Equality of byte sets allows additional markers and overlaps. -/
class ExactCover : Prop extends BytesWithin x lo hi, Covers x lo hi

/-- Equality of span sets excludes even additional zero-width markers. -/
class Singleton : Prop where
  valid : lo ≤ hi
  eq_singleton : offsets x = {⟨lo, hi - lo⟩}

/-- Exact byte cover with a unique owner for each byte. Use `Fits` to bound markers too. -/
class Partition : Prop extends ExactCover x lo hi where
  disjoint : PairwiseDisjoint x

abbrev BytesWithinUpTo := BytesWithin x 0 hi
abbrev FitsUpTo := Fits x 0 hi
abbrev StartsWithinUpTo := StartsWithin x 0 hi
abbrev OffsetsWithinUpTo := OffsetsWithin x 0 hi
abbrev CoversUpTo := Covers x 0 hi
abbrev CoversByOneUpTo := CoversByOne x 0 hi
abbrev ExactCoverUpTo := ExactCover x 0 hi
abbrev SingletonUpTo := Singleton x 0 hi
abbrev PartitionUpTo := Partition x 0 hi

end Predicates

structure SortedDisjoint where
  layout : Sorted
  disjoint : PairwiseDisjoint layout
  deriving DecidableEq

class HasDisjointOffsets (α : Type*) extends HasFiniteOffsets α where
  disjoint : ∀ x : α, @PairwiseDisjoint α toHasFiniteOffsets.toHasOffsets x

@[instance_reducible] def HasDisjointOffsets.ofFn (f : α → SortedDisjoint) :
    HasDisjointOffsets α where
  toHasFiniteOffsets := HasFiniteOffsets.ofFn (fun x => (f x).layout)
  disjoint x := @PairwiseDisjoint.mk α ⟨fun y => offsets (f y).layout⟩ x (f x).disjoint.unique

instance : HasDisjointOffsets SortedDisjoint := HasDisjointOffsets.ofFn id

@[simp] theorem offsets_toSorted [HasFiniteOffsets α] (x : α) :
    offsets (toSorted x) = offsets x :=
  Set.ext (HasFiniteOffsets.spec x)

theorem PairwiseDisjoint.congr {β : Type*} [HasOffsets α] [HasOffsets β] {x : α} {y : β}
    (h : PairwiseDisjoint x) (e : offsets x = offsets y) : PairwiseDisjoint y :=
  ⟨fun hs ht => h.unique (e.symm ▸ hs) (e.symm ▸ ht)⟩

instance [HasDisjointOffsets α] (x : α) : PairwiseDisjoint x :=
  HasDisjointOffsets.disjoint x

def SortedDisjoint.ofDisjoint [HasFiniteOffsets α] (x : α) (h : PairwiseDisjoint x) :
    SortedDisjoint :=
  ⟨toSorted x, h.congr (offsets_toSorted x).symm⟩

def toDisjoint [HasDisjointOffsets α] (x : α) : SortedDisjoint :=
  SortedDisjoint.ofDisjoint x inferInstance

@[simp] theorem offsets_toDisjoint [HasDisjointOffsets α] (x : α) :
    offsets (toDisjoint x) = offsets x := offsets_toSorted x

/-- Consume contiguous positive fields in order. Empty fields leave the cursor unchanged. -/
def contiguous : List Span → Nat → Nat → Bool
  | [], cursor, hi => cursor == hi
  | s :: xs, cursor, hi =>
    if s.length = 0 then contiguous xs cursor hi
    else s.start == cursor && contiguous xs s.stop hi

/-- Sufficient certificate for an anchored partition. Work scales with the number of fields,
even for large byte ranges. Empty markers can occur anywhere in the closed bounds. -/
def checkPartition (xs : List Span) (lo hi : Nat) : Bool :=
  contiguous xs lo hi && xs.all (fun s => decide (lo ≤ s.start ∧ s.stop ≤ hi))

end OffsetSet
end Silmaril
