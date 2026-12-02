module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor acquireIterator enterIterator restoreIterators)

/-- Validate yields in order. A non-string ends the scan before the next yield. -/
def collectJoinTexts (cursor : Cursor) (reversed : List String) : Except Error (List String) :=
  match _step : cursor.advance with
  | none => .ok reversed.reverse
  | some (.string text, rest) => collectJoinTexts rest (text :: reversed)
  | some (value, _) => .error (.stringJoinElementType value)
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases _step

def joinedByteSize (separator : String) (texts : List String) : Nat :=
  (texts.map String.utf8ByteSize).sum + separator.utf8ByteSize * (texts.length - 1)

/-- Validate all reached elements before applying the result ceiling. Build the
UTF-8 result only after the exact number of output bytes has been checked. -/
def stringJoinQuery (separator : String) (cursor : Cursor) : Except Error String := do
  let texts ← collectJoinTexts cursor []
  checkSequenceSize (joinedByteSize separator texts)
  return separator.intercalate texts

def stringJoinAt (separator : String) (source : Lists.Value) : Meaning Lists.Value := fun state =>
  match acquireIterator source state with
  | .error error reached =>
    .error (if error = .notIterable then .builtinType (.stringJoin separator) source else error) reached
  | .ok (guard, cursor) reached =>
    restoreIterators reached.iterators
      (fromExcept ((stringJoinQuery separator cursor).map Lists.Value.string) (enterIterator reached guard))

end Silmaril.Languages.Starlark.Functions.Builtins
