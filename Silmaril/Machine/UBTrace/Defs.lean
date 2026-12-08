module

public import Silmaril.Foundations.InfiniteTrace
public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.UB.Defs
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Set.Basic

/-! # UB-aware trace slices and the forgetful functor

A `UBRun Event` is a single execution outcome: a *completed* run (finite,
no UB), a run that hits *undefined behaviour* after an exact observed prefix,
or a *diverging* (genuinely infinite) run.

The **forgetful functor** `UBBeh.forget` interprets UB as an arbitrary
continuation: a run that hits UB after prefix `pfx` maps to every possible
continuation that begins with `pfx`.  This yields a monotone map

    UBBeh.forget : Set (UBRun Event) → Set (Continuation Event)

that is a **functor** between the preorder categories
`(Set (UBRun Event), ⊆) ⥤ (Set (Continuation Event), ⊆)`.

## Five verified properties (proved in `Thms`)

1. **Erasure identity**: on UB-free behaviors, `forget` does not expand
   any run beyond its exact events.
2. **Empty-prefix UB = unrestricted**: `ubAfter []` maps to all continuations.
3. **Suffix freedom**: the prefix before UB is fixed; only the *suffix* is
   free.
4. **Monotonicity**: `B ⊆ B' → B.forget ⊆ B'.forget`.
5. **Functoriality**: `forget` is a Mathlib `Functor` between preorder
   categories (identity and composition laws).

## No-UB WP (safety, not termination)

`UBBeh.ubFree` says no run in a behavior has UB.  This is a *safety*
property (the absence of UB cannot occur), not a termination guarantee.
It bridges to the existing `NoUB` framework from `Silmaril.Prelude.UB.Defs`.

## Memory API connection

`Memory.locationDefined` connects the UB-safety language to the existing
`Memory.readByte?` reader: an address is safe to read exactly when
`readByte?` succeeds.
-/

@[expose] public section

namespace Silmaril.Machine.UBTrace

open CategoryTheory

universe u

/-! ## 1.  Continuation: the erased run type -/

/-- A possible (erased) continuation: a finite completed event list, or a
genuinely infinite event stream.  This is the codomain of the forgetful
functor; finite and infinite completions are both present so that
genuinely-infinite runs and unbounded UB-tailed runs are distinguished. -/
inductive Continuation (Event : Type u) : Type u where
  /-- A run that produced this finite list of events, then terminated. -/
  | finite   : List Event → Continuation Event
  /-- A run that diverged, producing this infinite stream of events. -/
  | infinite : (Nat → Event) → Continuation Event

/-! ## 2.  UBRun: the UB-aware single-run type -/

/-- A single UB-aware run.
- `complete evs`: the run terminated normally with the event list `evs`.
- `ubAfter pfx`: the run observed the prefix `pfx` exactly, then hit UB.
  What can happen after `pfx` is unrestricted.
- `infinite str`: the run diverged, producing the stream `str`.

`complete` and `infinite` are UB-free; `ubAfter` is not. -/
inductive UBRun (Event : Type u) : Type u where
  /-- Completed run; the full event list is `evs`. -/
  | complete : List Event → UBRun Event
  /-- UB after the exact observed prefix `pfx`. -/
  | ubAfter  : List Event → UBRun Event
  /-- Diverging run with event stream `str`. -/
  | infinite : (Nat → Event) → UBRun Event

namespace UBRun

variable {Event : Type u}

/-- `r.isUB` holds exactly when `r` hit undefined behaviour. -/
def isUB : UBRun Event → Prop
  | ubAfter _ => True
  | complete _ | infinite _ => False

instance (r : UBRun Event) : Decidable r.isUB :=
  match r with
  | ubAfter  _ => isTrue trivial
  | complete _ => isFalse id
  | infinite _ => isFalse id

/-- Register `UBRun` in the existing `RecognizesUB` framework; `IsUB = isUB`. -/
instance instRecognizesUB : RecognizesUB (UBRun Event) := ⟨isUB⟩

/-- The exact events observed before the run ends or hits UB.  For a diverging
run the "terminal prefix" is undefined; we return `[]` to reflect that no
finite prefix is complete. -/
def observedPrefix : UBRun Event → List Event
  | complete evs => evs
  | ubAfter  pfx => pfx
  | infinite _   => []

/-- A stream `str` has `pfx` as a prefix iff its first `pfx.length` entries
match `pfx` pointwise. -/
def streamHasPrefix (pfx : List Event) (str : Nat → Event) : Prop :=
  ∀ i (h : i < pfx.length), str i = pfx[i]'h

/-- The possible continuations implied by a run after *forgetting* UB.
- `complete evs` maps to its unique finite continuation `{.finite evs}`.
- `ubAfter pfx` maps to every continuation whose first `pfx.length` entries
  match `pfx`; this includes both finite completions `pfx ++ sfx` (for any
  `sfx : List Event`) and infinite streams beginning with `pfx`.
- `infinite str` maps to its unique infinite continuation `{.infinite str}`.

This is the per-run object map of the forgetful functor. -/
def toContinuations : UBRun Event → Set (Continuation Event)
  | complete evs => {.finite evs}
  | ubAfter  pfx => {c | ∃ sfx : List Event, c = .finite (pfx ++ sfx)} ∪
                    {c | ∃ str : Nat → Event, c = .infinite str ∧ streamHasPrefix pfx str}
  | infinite str => {.infinite str}

end UBRun

/-! ## 3.  UBBeh: sets of UB-aware runs -/

/-- A UB-aware behavior: a set of UB-aware runs from some initial state. -/
abbrev UBBeh (Event : Type u) := Set (UBRun Event)

/-- Lift the per-run forgetful map to behavior sets: the union over all runs
of their possible continuations.  This is the object map of the forgetful
functor. -/
def UBBeh.forget {Event : Type u} (B : UBBeh Event) : Set (Continuation Event) :=
  ⋃ r ∈ B, r.toContinuations

/-- A behavior is **UB-free** if none of its runs exhibits undefined behaviour. -/
def UBBeh.ubFree {Event : Type u} (B : UBBeh Event) : Prop :=
  ∀ r ∈ B, ¬ r.isUB

/-! ## 4.  No-UB WP / safety connection -/

/-- `ubFree` rephrased using `NoUB` from the existing UB framework.
Bridges the per-run `NoUB` predicate (`Silmaril.Prelude.UB.Defs`) and the
per-behavior `ubFree`.  This is a *safety* property (no UB possible), not
a termination guarantee. -/
theorem UBBeh.ubFree_iff_allNoUB {Event : Type u} (B : UBBeh Event) :
    B.ubFree ↔ ∀ r ∈ B, NoUB r := Iff.rfl

/-! ## 5.  Memory API connection -/

/-- A memory address is *defined* (safe to read without UB) iff `readByte?`
succeeds.  Links the UB-safety language to the existing `Memory` reader API
(`Machine.Memory.readByte?`). -/
def Memory.locationDefined (m : Machine.Memory) (address : Nat) : Prop :=
  (m.readByte? address).isSome

end Silmaril.Machine.UBTrace
