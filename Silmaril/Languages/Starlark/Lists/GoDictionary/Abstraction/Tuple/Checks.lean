module

import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Thms
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Defs
meta import Silmaril.Languages.Starlark.Lists.GoDictionary.Guards.Defs

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

deriving instance DecidableEq for Except

private def int (value : Int) : Value := .scalar (.int value)
private def minusZero : Value := .scalar (.float 0x8000000000000000)

private def nest (leaf : Value) (levels : Nat) : Meaning Value :=
  (List.range levels).foldlM (fun value _ => allocateTuple [value]) leaf

private def wideKey (leaf second : Value) : Meaning Value := do
  let deep ← nest leaf 8
  let empty ← allocateTuple []
  allocateTuple [deep, second, empty]

private def buildKeys : Meaning (Value × Value × Value × Value × Value × Value) := do
  let stored ← wideKey (int 0) (.scalar (.bool false))
  let alias ← wideKey minusZero (.scalar (.bool false))
  let collision ← wideKey (int 4294967296) (.scalar (.bool false))
  let distinct ← wideKey (int 0) (int 0)
  let outside ← allocateTuple [stored]
  let outsideAlias ← allocateTuple [alias]
  pure (stored, alias, collision, distinct, outside, outsideAlias)

private def writeBoth (stateAndTable : State × Guards.Table) (item : Value × Value) :
    Option (State × Guards.Table) :=
  let (state, table) := stateAndTable
  match Guards.set state.heap table item.1 item.2, writeDict 0 item.1 item.2 state with
  | .ok () next, .ok () updated => some (updated, next)
  | _, _ => none

private def acceptedFixture : Option Bool := do
  let start : State := { heap := #[⟨.dict [], false⟩] }
  let ((stored, alias, collision, distinct, outside, outsideAlias), state) ←
    match buildKeys start with
    | .ok keys state => some (keys, state)
    | .error .. => none
  let (updated, table) ←
    [(stored, int 7), (collision, int 8), (distinct, int 9), (alias, int 10)].foldlM
      writeBoth (state, ({} : Guards.Table))
  let key ← profile state.heap stored
  let same ← profile state.heap alias
  let clash ← profile state.heap collision
  let entries ← (Comparison.dictionaryEntries updated.heap 0).toOption
  let physical := lookupEntry updated.heap (profile updated.heap) table.rows alias
  let canonical := Comparison.lookupDictionary updated.heap 0 alias
  pure (decide (
    key = same ∧ key.hash = clash.hash ∧ key.code ≠ clash.code ∧
    profile updated.heap stored = some key ∧
    profile (updated.heap.push ⟨.list [int 2], false⟩) stored = some key ∧
    table.rows.keys = [stored, collision, distinct] ∧ entries.map Entry.key = table.rows.keys ∧
    physical.toOption = canonical.toOption ∧
    physical = .ok (some ⟨stored, key.code, int 10⟩) ∧
    Comparison.lookupDictionary updated.heap 0 collision = .ok (some ⟨collision, clash.code, int 8⟩) ∧
    lookupEntry updated.heap (profile updated.heap) table.rows collision = .ok (some ⟨collision, clash.code, int 8⟩) ∧
    profile updated.heap outside = none ∧ profile updated.heap outsideAlias = none ∧
    Comparison.equalAt updated.heap Comparison.defaultDepth outside outsideAlias = .error .comparisonDepth) &&
    (match Guards.set updated.heap { table with activeIterators := 1 } alias (int 11) with
      | .error (.guard .activeIteration) after => decide (after.rows.keys = table.rows.keys)
      | _ => false) &&
    (match Guards.set updated.heap { table with frozen := true } alias (int 11) with
      | .error (.guard .frozen) after => decide (after.rows.keys = table.rows.keys)
      | _ => false))

#guard acceptedFixture = some true

-- A malformed heap cannot smuggle cached tuple codes through admission.
#guard
  let heap : Heap := #[
    ⟨.tuple [int 0] (some [.openTuple, .closeTuple]), false⟩,
    ⟨.tuple [.tuple 1] (some [.openTuple, .closeTuple]), false⟩,
    ⟨.tuple [.tuple 3] (some [.openTuple, .closeTuple]), false⟩]
  decide (profile heap (.tuple 0) = none ∧ profile heap (.tuple 1) = none ∧
    profile heap (.tuple 2) = none ∧ profile heap (.tuple 99) = none)

end Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple
