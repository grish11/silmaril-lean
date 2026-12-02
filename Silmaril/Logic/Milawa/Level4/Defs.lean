module

public import Silmaril.Logic.Milawa.Level3.Defs
public import Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Defs

@[expose] public section

namespace Silmaril.Milawa.Level4

/-- The cutoff method has its own pair of term-list spines. Other local
methods in the draft use NIL or inherit the Level 3 extras representation. -/
inductive Extras where
  | inherited (extras : Level3.Extras)
  | limsplitCutoff (extras : LimsplitCutoff.Extras)

abbrev Extras.none : Extras := .inherited .none

def Extras.isNil : Extras → Bool
  | .inherited extras => extras.isNil
  | .limsplitCutoff _ => false

def Extras.cutoff : Extras → Option LimsplitCutoff.Extras
  | .limsplitCutoff extras => some extras
  | .inherited _ => Option.none

inductive Appeal where
  | node (method : Level1.Method) (claim : Formula) (children : List Appeal) (extras : Extras)

def Appeal.claim : Appeal → Formula
  | .node _ claim _ _ => claim

end Silmaril.Milawa.Level4
