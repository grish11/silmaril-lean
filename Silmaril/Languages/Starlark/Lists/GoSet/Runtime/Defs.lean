module

public import Silmaril.Languages.Starlark.Lists.GoSet.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Runtime

/-- Bound input occurrences, including duplicates, not just live member count. -/
def inputLimit : Nat := 1024

/-- The first runtime slice has seed-free scalar keys. Keep the known
unhashable families distinct from supported-by-Go but excluded keys. -/
def checkKey : Value → Except Error Unit
  | .scalar _ => .ok ()
  | key@(.list _) | key@(.dict _) | key@(.set _) | key@(.range _) => .error (.unhashableKey key)
  | key => .error (.setKeyProfile key)

def storageError (key : Value) : GoDictionary.Error → Error
  | .runtime error => error
  | _ => .setKeyProfile key

/-- Plan from the reached heap, without editing it. The next key is not
read once input fuel is exhausted. A duplicate still consumes one step. -/
def collect (heap : Heap) : Nat → List Value → Storage → Except Error Storage
  | _, [], storage => .ok storage
  | 0, _ :: _, _ => .error .setWorkLimit
  | fuel + 1, key :: tail, storage => do
    checkKey key
    let next ← (GoSet.insert heap storage key).mapError (storageError key)
    collect heap fuel tail next

/-- Only omitted, list and tuple operands are admitted here. This is a
reached projection, not argument evaluation, builtin dispatch or iteration. -/
def project (heap : Heap) : Option Value → Except Error (List Value)
  | none => .ok []
  | some (.list address) =>
    match heap[address]? with
    | none => .error (.danglingAddress address)
    | some ⟨.list values, _⟩ => .ok values
    | some _ => .error (.wrongCellKind address)
  | some (.tuple address) => heap.tupleFields address
  | some value => .error (.setOperand value)

/-- Host-only allocation from an already prepared optional operand. The
published cell stores the ordered projection, not a reconstructed hash
table. No partially built cell is observable on a fault. -/
def allocate (operand : Option Value) : Meaning Value := fun state =>
  match (project state.heap operand).bind (fun values => collect state.heap inputLimit values empty) with
  | .error error => .error error state
  | .ok storage =>
    .ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set storage.elements, false⟩ }

def readCell (heap : Heap) (address : Address) : Except Error (List Value × Bool) :=
  match heap[address]? with
  | none => .error (.danglingAddress address)
  | some ⟨.set members, frozen⟩ => .ok (members, frozen)
  | some _ => .error (.wrongCellKind address)

/-- The live ordered members of a caller-supplied set address. No language
iterator, rendering route, or method invokes this observation yet. -/
def membersAt (address : Address) : Meaning (List Value) := fun state =>
  fromExcept ((readCell state.heap address).map Prod.fst) state

/-- Audit the receiver guards independently of any future mutation. A live
frozen receiver wins over an active iterator. This performs no write. -/
def guardMutable (address : Address) : Meaning Unit := fun state =>
  match readCell state.heap address with
  | .error error => .error error state
  | .ok (_, true) => .error (.frozen address) state
  | .ok (_, false) =>
    if address ∈ state.iterators then .error (.activeIteration address) state
    else .ok () state

end Silmaril.Languages.Starlark.Lists.GoSet.Runtime
