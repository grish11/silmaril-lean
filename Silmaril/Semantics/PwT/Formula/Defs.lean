module

public import Silmaril.Semantics.PwT.Action.Defs

/-!
# Expressions and formulas of The Leaky Semicolon

Adapted from `Language.v` and `Formula.v` in weakmemory/pwt (MIT, see
`NOTICES/PwT`). The four valuation spaces are independent. In particular,
writing a location and changing its Q predicate are separate substitutions.
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

structure World where
  loc : Loc → Value
  reg : Reg → Value
  ereg : Event → Value
  q : Loc → Bool

def World.setLoc (w : World) (x : Loc) (v : Value) : World :=
  { w with loc := fun y => if x = y then v else w.loc y }

def World.setReg (w : World) (r : Reg) (v : Value) : World :=
  { w with reg := fun s => if r = s then v else w.reg s }

def World.setEReg (w : World) (e : Event) (v : Value) : World :=
  { w with ereg := fun d => if e = d then v else w.ereg d }

def World.setQ (w : World) (x : Loc) (b : Bool) : World :=
  { w with q := fun y => if x = y then b else w.q y }

inductive Expr where
  | val (v : Value)
  | reg (r : Reg)
  | ereg (e : Event)
  deriving DecidableEq, Repr

namespace Expr

def eval (w : World) : Expr → Value
  | .val v => v
  | .reg r => w.reg r
  | .ereg e => w.ereg e

def usedRegs : Expr → List Reg
  | .reg r => [r]
  | _ => []

def usedERegs : Expr → List Event
  | .ereg e => [e]
  | _ => []

def substReg (n : Expr) (r : Reg) (m : Expr) : Expr :=
  match n with
  | .reg s => if r = s then m else .reg s
  | t => t

def substEReg (n : Expr) (e : Event) (m : Expr) : Expr :=
  match n with
  | .ereg d => if e = d then m else .ereg d
  | t => t

end Expr

inductive Formula where
  | eqEE (m n : Expr)
  | eqLE (x : Loc) (m : Expr)
  | q (x : Loc)
  | neg (p : Formula)
  | disj (p q : Formula)
  | ff
  deriving DecidableEq, Repr

namespace Formula

def tt : Formula := .neg .ff
def conj (p q : Formula) : Formula := .neg (.disj (.neg p) (.neg q))
def impl (p q : Formula) : Formula := .disj (.neg p) q
def disjList (ps : List Formula) : Formula := ps.foldr disj ff
def conjList (ps : List Formula) : Formula := ps.foldr conj tt

def eval (w : World) : Formula → Bool
  | .eqEE m n => m.eval w == n.eval w
  | .eqLE x m => w.loc x == m.eval w
  | .q x => w.q x
  | .neg p => !(p.eval w)
  | .disj p p₂ => p.eval w || p₂.eval w
  | .ff => false

def Holds (p : Formula) (w : World) : Prop := p.eval w = true
def Entails (p q : Formula) : Prop := ∀ w, p.Holds w → q.Holds w
def Equiv (p q : Formula) : Prop := ∀ w, p.Holds w ↔ q.Holds w
def Tautology (p : Formula) : Prop := ∀ w, p.Holds w
def Satisfiable (p : Formula) : Prop := ∃ w, p.Holds w

def substLoc (x : Loc) (m : Expr) : Formula → Formula
  | .eqLE y n => if x = y then .eqEE m n else .eqLE y n
  | .neg p => .neg (substLoc x m p)
  | .disj p p₂ => .disj (substLoc x m p) (substLoc x m p₂)
  | p => p

def mapExpr (f : Expr → Expr) : Formula → Formula
  | .eqEE m n => .eqEE (f m) (f n)
  | .eqLE x m => .eqLE x (f m)
  | .neg p => .neg (mapExpr f p)
  | .disj p p₂ => .disj (mapExpr f p) (mapExpr f p₂)
  | p => p

def substReg (r : Reg) (m : Expr) : Formula → Formula := mapExpr (·.substReg r m)

def substERegVal (e : Event) (v : Value) : Formula → Formula :=
  mapExpr (·.substEReg e (.val v))

def substERegValList (evs : List (Event × Value)) (p : Formula) : Formula :=
  evs.foldr (fun (e, v) t => substERegVal e v t) p

def substQ (t : Formula) (x : Loc) (replacement : Formula) : Formula :=
  match t with
  | .q y => if x = y then replacement else .q y
  | .neg p => .neg (substQ p x replacement)
  | .disj p p₂ => .disj (substQ p x replacement) (substQ p₂ x replacement)
  | p => p

def usedExprs : Formula → List Expr
  | .eqEE m n => [m, n]
  | .eqLE _ m => [m]
  | .neg p => usedExprs p
  | .disj p p₂ => usedExprs p ++ usedExprs p₂
  | _ => []

def usedRegs (p : Formula) : List Reg := p.usedExprs.flatMap Expr.usedRegs
def usedERegs (p : Formula) : List Event := p.usedExprs.flatMap Expr.usedERegs

def usedLocs : Formula → List Loc
  | .eqLE x _ => [x]
  | .neg p => usedLocs p
  | .disj p p₂ => usedLocs p ++ usedLocs p₂
  | _ => []

def usedQ : Formula → List Loc
  | .q x => [x]
  | .neg p => usedQ p
  | .disj p p₂ => usedQ p ++ usedQ p₂
  | _ => []

end Formula
end Silmaril.Semantics.PwT
