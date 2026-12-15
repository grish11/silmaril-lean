module

public import Silmaril.SSA.SimpleProfiles.Defs
public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Defs
public import Silmaril.SSA.MLIR.Arith.Defs

/-! # Acyclic scalar, memory and helper-call profiles of Neel Krishnaswami's λ_iter

A body is an intrinsically typed `SSA.Tm`. The additional check excludes
iteration. Its denotation is a tree of requests from exactly one dialect.
-/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles

open SQLite.CallsABI (Sig Vals Result)
open SQLite.CallsABI renaming Ty → Scalar

abbrev Code := _root_.SSA.Ty Scalar

def Den : Code → Type
  | .base t => t.Val
  | .unit => Unit
  | .prod a b => Den a × Den b
  | .zero => Empty
  | .sum a b => Sum (Den a) (Den b)

/-- A prototype's argument vector is a right-nested product ending in unit. -/
def argCode : List Scalar → Code
  | [] => .unit
  | t :: ts => .prod (.base t) (argCode ts)

def retCode : Option Scalar → Code
  | none => .unit
  | some t => .base t

def unpackArgs : (ts : List Scalar) → Den (argCode ts) → Vals ts
  | [], _ => ()
  | _ :: ts, (a, tail) => (a, unpackArgs ts tail)

def packRet : (t : Option Scalar) → Result t → Den (retCode t)
  | none, _ => ()
  | some _, v => v

def unpackRet : (t : Option Scalar) → Den (retCode t) → Result t
  | none, _ => ()
  | some _, v => v

/-- Modular arithmetic has no poison or overflow flags. Pointer identity is
tested separately. A literal pointer requires independent provenance at a lift. -/
inductive PureOp where
  | lit (t : Scalar) (v : t.Val)
  | binary (t : Scalar) (integer : t ≠ .ptr) (op : MLIR.Arith.BinOp)
  | isNull

def PureOp.src : PureOp → Code
  | .lit .. => .unit
  | .binary t .. => .prod (.base t) (.base t)
  | .isNull => .base .ptr

def PureOp.trg : PureOp → Code
  | .lit t _ | .binary t .. => .base t
  | .isNull => .sum .unit .unit

def PureOp.eval : (op : PureOp) → Den op.src → Den op.trg
  | .lit _ v, _ => v
  | .binary _ _ op, (x, y) => op.denote x y
  | .isNull, p => if (show BitVec 64 from p) = 0#64 then Sum.inl () else Sum.inr ()

def Dialect.ssa (d : Dialect) : _root_.SSA.Sig where
  Base := Scalar
  POp := PureOp
  EOp := d.Op
  psrc := PureOp.src
  ptrg := PureOp.trg
  esrc op := argCode (d.sig op).params
  etrg op := retCode (d.sig op).result

def Values : List Code → Type
  | [] => Unit
  | a :: as => Den a × Values as

variable {d : Dialect} {Γ : List Code} {a : Code} {ε : _root_.SSA.Eff}

def lookup {Γ : List Code} {a : Code} : _root_.SSA.Var (S := d.ssa) Γ a → Values Γ → Den a
  | .z, (v, _) => v
  | .s x, (_, vs) => lookup x vs

/-- Evaluate only finite, acyclic terms, including the untaken arms of cases
in the syntactic check. -/
def acyclic {ε : _root_.SSA.Eff} {s : _root_.SSA.Sig} {γ : _root_.SSA.Ctx s} {t : s.Ty} :
    _root_.SSA.Tm s ε γ t → Prop
  | .var _ | .unit => True
  | .pop _ x | .eop _ x | .inl x | .inr x | .abort x => acyclic x
  | .let_ x y | .letpair x y | .pair x y => acyclic x ∧ acyclic y
  | .case x l r => acyclic x ∧ acyclic l ∧ acyclic r
  | .iter .. => False

/-- Left-to-right evaluation with newest SSA binder first. -/
def denote {ε : _root_.SSA.Eff} {Γ : List Code} {a : Code} :
    (t : _root_.SSA.Tm d.ssa ε Γ a) → acyclic t → Values Γ → Tree d (Den a)
  | .var x, _, vs => .done (lookup x vs)
  | .unit, _, _ => .done ()
  | .pop op x, h, vs => (denote x h vs).bind fun v => .done (PureOp.eval op v)
  | .eop op x, h, vs => (denote x h vs).bind fun v =>
      .ask op (unpackArgs (d.sig op).params v) (fun r => .done (packRet (d.sig op).result r))
  | .let_ x y, h, vs => (denote x h.1 vs).bind fun v => denote y h.2 (v, vs)
  | .pair x y, h, vs => (denote x h.1 vs).bind fun u =>
      (denote y h.2 vs).bind fun v => .done (u, v)
  | .letpair x y, h, vs => (denote x h.1 vs).bind fun (u, v) => denote y h.2 (v, u, vs)
  | .inl x, h, vs => (denote x h vs).bind fun v => .done (Sum.inl v)
  | .inr x, h, vs => (denote x h vs).bind fun v => .done (Sum.inr v)
  | .case x l r, h, vs => (denote x h.1 vs).bind fun
      | .inl u => denote l h.2.1 (u, vs)
      | .inr v => denote r h.2.2 (v, vs)
  | .abort x, h, vs => (denote x h vs).bind Empty.elim
  | .iter .., h, _ => False.elim h

def inputs : (ts : List Scalar) → Vals ts → Values (ts.map .base)
  | [], _ => ()
  | _ :: ts, (a, tail) => (a, inputs ts tail)

/-- Prototype order at entry. Local names are de Bruijn binders. -/
structure Body (d : Dialect) (ε : _root_.SSA.Eff) (s : Sig) where
  term : _root_.SSA.Tm d.ssa ε (s.params.map .base) (retCode s.result)
  finite : acyclic term

def Body.tree {s : Sig} (f : Body d ε s) (args : s.Args) : Tree d s.Ret :=
  (denote f.term f.finite (inputs s.params args)).bind fun v => .done (unpackRet s.result v)

end Silmaril.SSA.SimpleProfiles
