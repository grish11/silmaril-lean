module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Defs
public import Iris.BI.Lib.Fixpoint

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open Iris Iris.OFE Iris.BI

/-- Logical phases may change across a pair of steps. The physical slot
is fixed and both cursors carry the original physical pools. -/
structure Position (Phase : Type) where
  phase : Phase
  slot : Nat
  target : Example18.Pool
  source : Example18.Pool

instance {Phase : Type} : OFE (Position Phase) := OFE.ofDiscrete _

def Position.after {Phase : Type} (p : Position Phase) (phase : Phase)
    (t s : Example18.Pool) : Position Phase :=
  ⟨phase, p.slot, t, s⟩

abbrev Step := OpenCall.LeafStep
abbrev Assertion (GF : BundledGFunctors) (Phase : Type) := Position Phase → IProp GF

variable {GF : BundledGFunctors} {Phase : Type}

local bi (IProp GF)

/-- The world and selected linear resources are provided at actual pools.
Both selected slots must exist and the current source pool must be safe. -/
def Input (sourceStep : Step) (world localResources : Assertion GF Phase)
    (p : Position Phase) : IProp GF :=
  iprop(⌜Concurrent.PoolSafe sourceStep p.source ∧
      (p.target.threads[p.slot]?).isSome = true ∧ (p.source.threads[p.slot]?).isSome = true⌝ ∗
    world p ∗ localResources p)

/-- Every actual selection of this target slot has a linear handler. -/
def Select (targetStep : Step) (p : Position Phase)
    (handle : Example18.Pool → IProp GF) : IProp GF :=
  iprop(⌜∃ next, Concurrent.PoolStep targetStep p.target p.slot next⌝ ∗
    (∀ next : Example18.Pool, ⌜Concurrent.PoolStep targetStep p.target p.slot next⌝ -∗ |==> handle next))

/-- Positive source progress is outside the guard. The restored input and
outer recursive assertion stay together under one later. -/
def Matched (sourceStep : Step) (world localResources rec : Assertion GF Phase)
    (p : Position Phase) (next : Example18.Pool) : IProp GF :=
  iprop(∃ phase : Phase, ∃ back : Example18.Pool,
    ⌜Concurrent.PoolStep sourceStep p.source p.slot back⌝ ∗
    ▷ (Input sourceStep world localResources (p.after phase next back) ∗ rec (p.after phase next back)))

/-- The paired-only handler remains available to the protected write rule. -/
def Advance (targetStep sourceStep : Step) (world localResources rec : Assertion GF Phase)
    (p : Position Phase) : IProp GF :=
  Select targetStep p (Matched sourceStep world localResources rec p)

/-- The target step restores the input at the same source pool and slot.
Only the least-recursive assertion is available in this branch. -/
def TargetOnly (sourceStep : Step) (world localResources least : Assertion GF Phase)
    (p : Position Phase) (next : Example18.Pool) : IProp GF :=
  iprop(∃ phase : Phase,
    Input sourceStep world localResources (p.after phase next p.source) ∗
      least (p.after phase next p.source))

/-- The postcondition or the two branches available per actual target selection. -/
def LayerOutcome (targetStep sourceStep : Step) (world localResources post rec least : Assertion GF Phase)
    (p : Position Phase) : IProp GF :=
  iprop((world p ∗ post p) ∨ Select targetStep p
    (fun next => iprop(TargetOnly sourceStep world localResources least p next ∨
      Matched sourceStep world localResources rec p next)))

def layer (targetStep sourceStep : Step) (world localResources post rec least : Assertion GF Phase)
    (p : Position Phase) : IProp GF :=
  iprop(Input sourceStep world localResources p -∗ |==>
    LayerOutcome targetStep sourceStep world localResources post rec least p)

/-- Close the target-only arm by induction before tying the outer OFE knot. -/
def body (targetStep sourceStep : Step) (world localResources post rec : Assertion GF Phase) :
    Assertion GF Phase :=
  bi_least_fixpoint (layer targetStep sourceStep world localResources post rec)

def Outcome (targetStep sourceStep : Step) (world localResources post rec : Assertion GF Phase) :
    Assertion GF Phase :=
  LayerOutcome targetStep sourceStep world localResources post rec
    (body targetStep sourceStep world localResources post rec)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
