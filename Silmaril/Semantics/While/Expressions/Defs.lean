module

public import Silmaril.Semantics.While.Syntax.Defs

/-! # WHILE expressions and assignments

These finite trees store binary operators as Lean functions. Renaming preserves
the operators and the order and bracketing of their operands. No evaluation
order, state model or atomicity is specified here. Other expression signatures
can use `Syntax.Cmd` and `Syntax.PCmd` directly.
-/

@[expose] public section

namespace Silmaril.Semantics.While

universe u v w u' w'

/-- Value expressions over identifiers `ι` and values `V`. -/
inductive VExpr (ι : Type u) (V : Type v) : Type (max u v) where
  | val (v : V)
  | var (x : ι)
  | bin (op : V → V → V) (l r : VExpr ι V)

/-- Boolean expressions with relations on value expressions. -/
inductive BExpr (ι : Type u) (V : Type v) : Type (max u v) where
  | lit (b : Bool)
  | rel (op : V → V → Bool) (l r : VExpr ι V)
  | not (b : BExpr ι V)
  | conn (op : Bool → Bool → Bool) (l r : BExpr ι V)

/-- Command leaves. Use `Empty` for `X` to admit only assignments. -/
inductive Atom (ι : Type u) (V : Type v) (X : Type w) : Type (max u v w) where
  | assign (x : ι) (e : VExpr ι V)
  | extra (x : X)

/-- Sequential programs, for example `Program String UInt8 Empty`. -/
abbrev Program (ι : Type u) (V : Type v) (X : Type w) :=
  Syntax.Cmd (Atom ι V X) (BExpr ι V)

/-- Programs admitting parallel composition in any subtree. -/
abbrev PProgram (ι : Type u) (V : Type v) (X : Type w) :=
  Syntax.PCmd (Atom ι V X) (BExpr ι V)

variable {ι : Type u} {ι' : Type u'} {V : Type v} {X : Type w} {X' : Type w'}

/-- Rename variable leaves, keeping values and operators unchanged. -/
def VExpr.map (f : ι → ι') : VExpr ι V → VExpr ι' V
  | .val v => .val v
  | .var x => .var (f x)
  | .bin op l r => .bin op (l.map f) (r.map f)

/-- Rename variables in both operands of every relation. -/
def BExpr.map (f : ι → ι') : BExpr ι V → BExpr ι' V
  | .lit b => .lit b
  | .rel op l r => .rel op (l.map f) (r.map f)
  | .not b => .not (b.map f)
  | .conn op l r => .conn op (l.map f) (r.map f)

/-- Rename assignment targets and expressions. The caller supplies the
translation of extension leaves, which may itself depend on `f`. -/
def Atom.map (f : ι → ι') (h : X → X') : Atom ι V X → Atom ι' V X'
  | .assign x e => .assign (f x) (e.map f)
  | .extra x => .extra (h x)

end Silmaril.Semantics.While
