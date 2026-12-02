module

public import Silmaril.Languages.Python.Core.Module.TupleDispatch.Defs

/-! # Exact stock Python set members -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Module.StockSet

/-- A stock hashable atom or a flat tuple of stock hashable atoms. -/
inductive Member where
  | atom (value : TupleDispatch.Element)
  | tuple (contents : List TupleDispatch.Element)
  deriving DecidableEq, Repr

def Member.equal : Member → Member → Bool
  | .atom left, .atom right => left.equal right
  | .tuple left, .tuple right => TupleDispatch.equalContents left right
  | _, _ => false

def equalContents (left right : List Member) : Bool :=
  left.all (fun member => right.any (member.equal ·)) &&
    right.all (fun member => left.any (member.equal ·))

end Silmaril.Languages.Python.Core.Module.StockSet
