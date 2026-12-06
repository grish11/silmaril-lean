module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.Iteration

/-- Sequential consumers need not know their input's yield count. A byte
measure is not exposed as a length, even for an exhausted rune cursor. -/
inductive SequentialCursor where
  | counted (cursor : Cursor)
  | runes (ordinal : Bool) (cursor : RuneCursor)

/-- A test for end of input, without decoding or advancing another item. -/
def SequentialCursor.exhausted : SequentialCursor → Bool
  | .counted cursor => cursor.exhausted
  | .runes _ cursor => decide (cursor.source.size ≤ cursor.offset)

def SequentialCursor.advance : SequentialCursor → Option (Value × SequentialCursor)
  | .counted cursor => cursor.advance.map fun (item, rest) => (item, .counted rest)
  | .runes ordinal cursor => cursor.advance.map fun (c, rest) => (runeValue ordinal c, .runes ordinal rest)

/-- A finite observation of all yields, for specifications of ordered
prefixes and returned representatives. Streaming consumers need not call it. -/
def SequentialCursor.collect : SequentialCursor → List Value
  | .counted cursor => cursor.collect
  | .runes ordinal cursor => cursor.collect ordinal

inductive SequentialSteps : SequentialCursor → Option (Value × SequentialCursor) → Prop where
  | countedEnd {cursor : Cursor} : cursor.advance = none → SequentialSteps (.counted cursor) none
  | countedNext {cursor rest : Cursor} {item : Value} : cursor.advance = some (item, rest) →
      SequentialSteps (.counted cursor) (some (item, .counted rest))
  | runeEnd {ordinal : Bool} {cursor : RuneCursor} : RuneSteps cursor none → SequentialSteps (.runes ordinal cursor) none
  | runeNext {ordinal : Bool} {cursor rest : RuneCursor} {c : Char} : RuneSteps cursor (some (c, rest)) →
      SequentialSteps (.runes ordinal cursor) (some (runeValue ordinal c, .runes ordinal rest))

end Silmaril.Languages.Starlark.Lists.Iteration
