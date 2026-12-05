module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Runtime

/-- The set budget counts input occurrences for construction and live members
for snapshot validation. -/
def inputLimit : Nat := 1024

def keyFault : Value → Error
  | key@(.list _) | key@(.dict _) | key@(.set _) | key@(.range _) => .unhashableKey key
  | key => .setKeyProfile key

/-- The seed-free scalar profile shared by construction and snapshot operations. -/
def checkKey : Value → Except Error Unit
  | .scalar _ => .ok ()
  | key => .error (keyFault key)

def keyCode : Value → Except Error ScalarKey
  | .scalar value => .ok (ScalarKey.ofValue value)
  | key => .error (keyFault key)

def readCell (heap : Heap) (address : Address) : Except Error (List Value × Bool) :=
  match heap[address]? with
  | none => .error (.danglingAddress address)
  | some ⟨.set members, frozen⟩ => .ok (members, frozen)
  | some _ => .error (.wrongCellKind address)

end Silmaril.Languages.Starlark.Lists.GoSet.Runtime

namespace Silmaril.Languages.Starlark.Lists.GoSet.Snapshot

open GoSet.Runtime (keyCode readCell inputLimit)

/-- Validate the entire bounded snapshot, even after finding a match. A host
cell can contain malformed members, unlike a published constructor result. -/
def memberCodes : Nat → List Value → Except Error (List ScalarKey)
  | _, [] => .ok []
  | 0, _ :: _ => .error .setWorkLimit
  | fuel + 1, key :: rest => do
    let code ← keyCode key
    let codes ← memberCodes fuel rest
    .ok (code :: codes)

/-- Reached typed read, query validation (even for an empty set), then bounded
snapshot lookup. Neither freeze nor active iterators restrict a read. -/
def contains (heap : Heap) (address : Address) (key : Value) : Except Error Bool := do
  let (members, _) ← readCell heap address
  let code ← keyCode key
  let codes ← memberCodes inputLimit members
  .ok (decide (code ∈ codes))

end Silmaril.Languages.Starlark.Lists.GoSet.Snapshot
