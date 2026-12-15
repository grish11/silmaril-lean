module

public import Silmaril.Prelude.OffsetSet.Thms
public import Mathlib.Data.Finmap
public import Mathlib.Data.Finsupp.Defs

/-! Finite partial functions retain explicit zeros. Natural-valued finitely supported
functions enumerate only nonzero values. Both use the same canonical span order. -/

@[expose] public section

namespace Silmaril.OffsetSet

abbrev PartialMap := Finmap (fun _ : Nat => Nat)

/-- All keys participate, including those with size zero. -/
def partialGraph (f : PartialMap) : Finset Span :=
  f.keys.image fun i => ⟨i, (f.lookup i).getD 0⟩

/-- A zero size represents absence. -/
def supportGraph (f : Nat →₀ Nat) : Finset Span :=
  f.support.image fun i => ⟨i, f i⟩

instance : HasFiniteOffsets PartialMap where
  offsets f := offsets (partialGraph f)
  toSorted f := ofFinset (partialGraph f)
  spec f s := HasFiniteOffsets.spec (partialGraph f) s

instance : HasFiniteOffsets (Nat →₀ Nat) where
  offsets f := offsets (supportGraph f)
  toSorted f := ofFinset (supportGraph f)
  spec f s := HasFiniteOffsets.spec (supportGraph f) s

/-- Subfamilies of canonical finite sets. -/
abbrev Functional := {x : Sorted // RightUnique x}
abbrev PositiveFunctional := {x : Sorted // RightUnique x ∧ Positive x}

instance : HasFiniteOffsets Functional := HasFiniteOffsets.ofFn Subtype.val
instance : HasFiniteOffsets PositiveFunctional := HasFiniteOffsets.ofFn Subtype.val

/-- Build a finite map, preferring the first entry at each start. The inverse on
right-unique sets never has to choose between distinct sizes. -/
def partialMapOfSpans : List Span → PartialMap
  | [] => ∅
  | s :: xs => (partialMapOfSpans xs).insert s.start s.length

/-- Extend by zero and drop any explicit zero entries from the support. -/
def PartialMap.toFinsupp (f : PartialMap) : Nat →₀ Nat where
  support := f.keys.filter (fun i => (f.lookup i).getD 0 ≠ 0)
  toFun i := (f.lookup i).getD 0
  mem_support_toFun i := by
    rw [Finset.mem_filter, Finmap.mem_keys, ← Finmap.lookup_isSome]
    cases f.lookup i <;> simp

end Silmaril.OffsetSet
