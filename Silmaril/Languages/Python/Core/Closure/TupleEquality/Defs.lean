module

public import Silmaril.Languages.Python.Core.Closure.Defs

/-! A read-only equality profile for a fresh flat integer tuple and a closed
literal tuple. This is not installed in the generic helper dispatcher. -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.TupleEquality

open Core.Module.TupleDispatch (Element)

/-- Separate exact integers from Python's wider numeric equality (notably
`bool` versus `int`). Reject the entire operand outside the bounded profile. -/
def Element.exactInt? : Element → Option Int
  | .int n => some n
  | _ => none

def integers? (items : List Element) : Option (List Int) :=
  if 0 < items.length ∧ items.length ≤ 3 then items.mapM Element.exactInt?
  else none

/-- The actual must carry an allocated witness in the reached heap. The
expected value is the existing nonallocating literal representation. A
constant-origin witness is not evidence of a fresh return. -/
def prepare (heap : Heap) (actual expected : Value) : Except Failure (List Int × List Int) := do
  let .tupleObject object := actual | throw .unsupportedEqualityOperands
  let .tuple literal := expected | throw .unsupportedEqualityOperands
  if heap.tupleWitness? object = some .allocated then
    let some left := integers? object.contents | throw .unsupportedEqualityOperands
    let some right := integers? literal | throw .unsupportedEqualityOperands
    return (left, right)
  else throw .unsupportedEqualityOperands

inductive Comparison where
  | equal
  | unequal (actual expected : List Int)
  deriving DecidableEq, Repr

/-- No allocations, conversions, or callbacks. On inequality retain the
ordered values of both operands, not a reconstruction of the call. -/
def compare (heap : Heap) (actual expected : Value) : Except Failure Comparison := do
  let (left, right) ← prepare heap actual expected
  return if left = right then .equal else .unequal left right

end Silmaril.Languages.Python.Core.Closure.TupleEquality
