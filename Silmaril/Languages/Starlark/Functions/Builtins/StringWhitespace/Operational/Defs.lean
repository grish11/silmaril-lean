module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringWhitespace.Defs
public import Silmaril.Languages.Starlark.Lists.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists (Outcome State)

/-- An exhausted scan accepts. A reached nonspace rejects without scanning its tail. -/
inductive SpaceScans : List Char → Bool → Prop where
  | done : SpaceScans [] true
  | nonspace {c : Char} {rest : List Char} : ¬ IsSplitSpace c → SpaceScans (c :: rest) false
  | space {c : Char} {rest : List Char} {flag : Bool} :
      IsSplitSpace c → SpaceScans rest flag → SpaceScans (c :: rest) flag

/-- The empty receiver is false. Success preserves every part of the dispatch store. -/
inductive StringSpaceTests (state : State) (text : String) : Outcome Lists.Value → Prop where
  | empty : text = "" → StringSpaceTests state text (.ok (.scalar (.bool false)) state)
  | scanned {flag : Bool} : text ≠ "" → SpaceScans text.toList flag →
      StringSpaceTests state text (.ok (.scalar (.bool flag)) state)

end Silmaril.Languages.Starlark.Functions.Builtins
