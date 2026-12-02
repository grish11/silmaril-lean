module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringJoin.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor acquireIterator)

/-- Read the elements in yield order and stop at the first wrong type. -/
inductive JoinTexts : Cursor → Except Error (List String) → Prop where
  | done {cursor : Cursor} : cursor.advance = none → JoinTexts cursor (.ok [])
  | badType {cursor rest : Cursor} {value : Lists.Value} :
      cursor.advance = some (value, rest) → (∀ text, value ≠ .string text) →
      JoinTexts cursor (.error (.stringJoinElementType value))
  | text {cursor rest : Cursor} {text : String} {out : Except Error (List String)} :
      cursor.advance = some (.string text, rest) → JoinTexts rest out →
      JoinTexts cursor (out.map (text :: ·))

inductive JoinResults (separator : String) (cursor : Cursor) : Except Error String → Prop where
  | elementError {error : Error} : JoinTexts cursor (.error error) → JoinResults separator cursor (.error error)
  | tooLarge {texts : List String} : JoinTexts cursor (.ok texts) →
      sequenceSizeLimit < (separator.intercalate texts).utf8ByteSize →
      JoinResults separator cursor (.error (.sequenceSizeLimit (separator.intercalate texts).utf8ByteSize))
  | joined {texts : List String} : JoinTexts cursor (.ok texts) →
      (separator.intercalate texts).utf8ByteSize ≤ sequenceSizeLimit →
      JoinResults separator cursor (.ok (separator.intercalate texts))

/-- A cursor exit yields the state before installing its own guard.
The immutable result needs no language heap cell. -/
inductive StringJoins (state : State) (separator : String) (source : Lists.Value) :
    Outcome Lists.Value → Prop where
  | notIterable {reached : State} : acquireIterator source state = .error .notIterable reached →
      StringJoins state separator source (.error (.builtinType (.stringJoin separator) source) reached)
  | readError {error : Error} {reached : State} : acquireIterator source state = .error error reached →
      error ≠ .notIterable → StringJoins state separator source (.error error reached)
  | cursor {guard : Option Address} {cursor : Cursor} {reached : State} {result : Except Error String} :
      acquireIterator source state = .ok (guard, cursor) reached → JoinResults separator cursor result →
      StringJoins state separator source
        (match result with
         | .ok text => .ok (.string text) reached
         | .error error => .error error reached)

end Silmaril.Languages.Starlark.Functions.Builtins
