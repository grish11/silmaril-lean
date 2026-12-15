module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.StructPair.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Validate.StructCycle

open Binary.Decode.NumericGroups

/-- One recursive group. Every member is an unnamed final struct without
supertypes or descriptors, with one immutable nullable indexed reference. -/
def group (edges : List Nat) : Target.BRecType :=
  (edges.map fun i => (none, StructPair.member i)).toArray

def types (pre post : List Signature) (edges : List Nat) : List Target.BRecType :=
  pre.map single ++ group edges :: post.map single

/-- The absolute target of relative member j. The last edge closes the cycle. -/
def next (base n j : Nat) : Nat := base + (j + 1) % n

def targets (base n : Nat) : List Nat := (List.range n).map (next base n)

/-- One directed cycle between numeric singleton groups. The suffix starts
at absolute index `pre.length + n`, one group ordinal after the cycle. -/
def cycle (pre post : List Signature) (n : Nat) (_hn : 2 ≤ n) : List Target.BRecType :=
  types pre post (targets pre.length n)

end Silmaril.Wasm.Wax.Full.Validate.StructCycle
