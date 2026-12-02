module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Defs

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

/-- A positive source step is outside the guard. The restored input and
recursive assertion stay together under one later at the actual successors. -/
def Advance (targetStep sourceStep : Step) (world localResources rec : Assertion GF Phase)
    (p : Position Phase) : IProp GF :=
  iprop(⌜∃ next, Concurrent.PoolStep targetStep p.target p.slot next⌝ ∗
    (∀ next : Example18.Pool, ⌜Concurrent.PoolStep targetStep p.target p.slot next⌝ -∗ |==>
      ∃ phase : Phase, ∃ back : Example18.Pool,
        ⌜Concurrent.PoolStep sourceStep p.source p.slot back⌝ ∗
        ▷ (Input sourceStep world localResources (p.after phase next back) ∗ rec (p.after phase next back))))

/-- A local postcondition can consume the slot resources, with the world
returned. Otherwise the selected target step requires paired source progress. -/
def Outcome (targetStep sourceStep : Step) (world localResources post rec : Assertion GF Phase)
    (p : Position Phase) : IProp GF :=
  iprop((world p ∗ post p) ∨ Advance targetStep sourceStep world localResources rec p)

def body (targetStep sourceStep : Step) (world localResources post rec : Assertion GF Phase)
    (p : Position Phase) : IProp GF :=
  iprop(Input sourceStep world localResources p -∗ |==>
    Outcome targetStep sourceStep world localResources post rec p)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
