module

public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs

/-!
# Executable witnesses for expression program orders (§3.2)

Supply one value per read occurrence. Two occurrences of the same
location can read different values. The product at a binary node records
choices for both operands, without imposing an order on their events.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso

universe u v w
variable {Loc : Type u} {Loc' : Type v} {Val : Type w}

/-- Read choices for an integer expression. Constants need no input. -/
def VExp.Reads : VExp Loc Val → Type w
  | .val _ => PUnit
  | .var _ => Val
  | .bin _ a b => a.Reads × b.Reads

/-- Boolean connectives evaluate both operands. -/
def BExp.Reads : BExp Loc Val → Type w
  | .lit _ => PUnit
  | .not b => b.Reads
  | .rel _ a b => a.Reads × b.Reads
  | .conn _ a b => a.Reads × b.Reads

/-- Combine two expression results by parallel composition. -/
def evalBinary {A B : Type*} (op : A → A → B) (a b : TPomset Loc Val × A) :
    TPomset Loc Val × B :=
  (Pomset.par a.1 b.1, op a.2 b.2)

/-- Choose a member of `P_PO(e)`, retaining its events. -/
def VExp.evalPo : (e : VExp Loc Val) → e.Reads → TPomset Loc Val × Val
  | .val v, _ => (Pomset.single .skip, v)
  | .var x, v => (Pomset.single (.read x v), v)
  | .bin op a b, r => evalBinary op (a.evalPo r.1) (b.evalPo r.2)

/-- Choose a member of `P_PO(b)`. Negation preserves the operand's events. -/
def BExp.evalPo : (b : BExp Loc Val) → b.Reads → TPomset Loc Val × Bool
  | .lit t, _ => (Pomset.single .skip, t)
  | .not b, r => let p := b.evalPo r; (p.1, !p.2)
  | .rel op a b, r => evalBinary op (a.evalPo r.1) (b.evalPo r.2)
  | .conn op a b, r => evalBinary op (a.evalPo r.1) (b.evalPo r.2)

/-- Rename locations without changing values or operators. -/
def VExp.rename (f : Loc → Loc') : VExp Loc Val → VExp Loc' Val
  | .val v => .val v
  | .var x => .var (f x)
  | .bin op a b => .bin op (a.rename f) (b.rename f)

/-- Rename all location occurrences in a test. -/
def BExp.rename (f : Loc → Loc') : BExp Loc Val → BExp Loc' Val
  | .lit t => .lit t
  | .not b => .not (b.rename f)
  | .rel op a b => .rel op (a.rename f) (b.rename f)
  | .conn op a b => .conn op (a.rename f) (b.rename f)

/-- Rename the targets as well as the reads of a §3.1 command. -/
def Cmd.rename (f : Loc → Loc') : Cmd Loc Val → Cmd Loc' Val
  | .skip => .skip
  | .assign x e => .assign (f x) (e.rename f)
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .par a b => .par (a.rename f) (b.rename f)
  | .ite b a c => .ite (b.rename f) (a.rename f) (c.rename f)
  | .whileDo b a => .whileDo (b.rename f) (a.rename f)

/-- Read choices from one fixed valuation, for interference-free comparisons. -/
def VExp.snapshot (h : Loc → Val) : (e : VExp Loc Val) → e.Reads
  | .val _ => .unit
  | .var x => h x
  | .bin _ a b => (a.snapshot h, b.snapshot h)

/-- Choose all reads of a test from one fixed valuation. -/
def BExp.snapshot (h : Loc → Val) : (b : BExp Loc Val) → b.Reads
  | .lit _ => .unit
  | .not b => b.snapshot h
  | .rel _ a b => (a.snapshot h, b.snapshot h)
  | .conn _ a b => (a.snapshot h, b.snapshot h)

/-- Relabel actions for the comparison of expression pomsets. -/
def Act.rename (f : Loc → Loc') : Act Loc Val → Act Loc' Val
  | .skip => .skip
  | .read x v => .read (f x) v
  | .write x v => .write (f x) v
  | .bufWrite x v => .bufWrite (f x) v

end Silmaril.Semantics.SparcTso
