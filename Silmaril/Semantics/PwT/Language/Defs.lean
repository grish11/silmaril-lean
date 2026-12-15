module

public import Silmaril.Semantics.PwT.Formula.Defs
public import Std.Data.TreeMap.Basic

/-! The fixed-location language of weakmemory/pwt, Language.v.
See the MIT notice in `NOTICES/PwT`. -/

@[expose] public section

namespace Silmaril.Semantics.PwT

inductive Stmt where
  | skip
  | assign (r : Reg) (m : Expr)
  | read (r : Reg) (x : Loc) (μ : Mode)
  | write (x : Loc) (μ : Mode) (m : Expr)
  | fence (μ : Mode)
  | ite (m : Expr) (left right : Stmt)
  | seq (left right : Stmt)
  | par (left right : Stmt)
  deriving DecidableEq, Repr

def Stmt.usedRegs : Stmt → List Reg
  | .skip | .fence _ => []
  | .assign r m => r :: m.usedRegs
  | .read r .. => [r]
  | .write _ _ m => m.usedRegs
  | .ite m a b => m.usedRegs ++ a.usedRegs ++ b.usedRegs
  | .seq a b | .par a b => a.usedRegs ++ b.usedRegs

def Stmt.usedLocs : Stmt → List Loc
  | .skip | .fence _ | .assign .. => []
  | .read _ x _ | .write x .. => [x]
  | .ite _ a b | .seq a b | .par a b => a.usedLocs ++ b.usedLocs

def Stmt.NoERegs : Stmt → Prop
  | .skip | .fence _ | .read .. => True
  | .assign _ m | .write _ _ m => m.usedERegs = []
  | .ite m a b => m.usedERegs = [] ∧ a.NoERegs ∧ b.NoERegs
  | .seq a b | .par a b => a.NoERegs ∧ b.NoERegs

/-- Finite thread map. The artifact interprets statements at a given thread. -/
abbrev Program := Std.TreeMap ThreadId Stmt (fun a b => compare a.val b.val)

end Silmaril.Semantics.PwT
