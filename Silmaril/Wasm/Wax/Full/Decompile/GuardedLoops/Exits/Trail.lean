module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Core

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits

/-- A uniform wrapped context is the base case. The newest frame comes first. -/
inductive Trail where
  | base
  | bare (outer : Trail)
  | wrapped (outer : Trail)
  deriving DecidableEq, Repr

/-- With only wrapped scopes, each source target is three labels farther out. -/
def jump (i : Nat) := 2 + 3 * i

def Trail.distance : Trail → Nat → Nat
  | .base, i => jump i
  | .bare t, i => t.distance i + 2
  | .wrapped _, 0 => 2
  | .wrapped t, i + 1 => t.distance i + 3

/-- Only source-block depths in the current environment can be inverted. -/
def position (n d : Nat) : Option Nat :=
  let i := d / 3
  if i < n ∧ jump i = d then some i else none

/-- Peel generated frames without counting them as source targets. -/
def Trail.locate : Trail → Nat → Nat → Option Nat
  | .base, n, d => position n d
  | .bare t, n, d => t.locate n (d - 2)
  | .wrapped _, 0, _ => none
  | .wrapped t, n + 1, d =>
    if d = 2 then some 0 else (t.locate n (d - 3)).map Nat.succ

end Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits
