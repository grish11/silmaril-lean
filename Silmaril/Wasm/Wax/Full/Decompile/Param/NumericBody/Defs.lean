module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLit.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs

@[expose] public section

/-! # Single-result numeric bodies

The grammar describes hole-free Core trees and their ordinary WAX expressions.
A body writes complete trees to initialized locals, then leaves exactly one
value. The call rule reads the validation context at the absolute function
index. It places no restriction on arity, target order or recursion.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody

open Wasm.Validation

/-- One operand in a function body, before source locations are assigned. -/
structure Operand where
  term : Fold.Term
  type : Wasm.NumType
  wax : Instr Loc

def Operand.int (t : Wasm.IntType) (b : BitVec t.width) : Operand :=
  ⟨.node (.intConst t b) 0 [] [], .int t, litWax t b⟩

def Operand.float (t : Wasm.FloatType) (b : BitVec t.width) : Operand :=
  ⟨.node (.floatConst t b) 0 [] [], .float t, floatWax t b⟩

def Operand.get (k : Wasm.LocalIdx) (t : Wasm.NumType) : Operand :=
  ⟨.node (.localGet k) 0 [] [], t, Convert.mk (.get (Convert.ident (Convert.localName k.toNat)))⟩

def Operand.ibin (t : Wasm.IntType) (o : Wasm.IntBinOp) (a b : Operand) : Operand :=
  ⟨.node (.intBinOp t o) 0 [a.term, b.term] [], .int t, binBody o a.wax b.wax⟩

def Operand.fbin (t : Wasm.FloatType) (o : Wasm.FloatBinOp) (a b : Operand) : Operand :=
  ⟨.node (.floatBinOp t o) 0 [a.term, b.term] [], .float t, fbinWax o a.wax b.wax⟩

def Operand.call (f : Wasm.FuncIdx) (t : Wasm.NumType) (args : List Operand) : Operand :=
  ⟨.node (.call f) 0 (args.map Operand.term) [], t,
    Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName f.toNat))))
      (args.map Operand.wax))⟩

inductive Value (C : Context) : Operand → Prop where
  | int t b : Value C (.int t b)
  | float t b : Value C (.float t b)
  | get k t (slot : C.locals[k.toNat]? = some ⟨.set, Ty.num t⟩) : Value C (.get k t)
  | ibin t o {a b} (left : Value C a) (right : Value C b)
      (types : a.type = .int t ∧ b.type = .int t) : Value C (.ibin t o a b)
  | fbin t o {a b} (left : Value C a) (right : Value C b)
      (types : a.type = .float t ∧ b.type = .float t) : Value C (.fbin t o a b)
  | call f t args {d ps rs} (target : C.funcs[f.toNat]? = some d) (sig : funcOfDef? d = some (ps, rs))
      (params : ps.toList = args.map fun a => Ty.num a.type) (result : rs.toList = [Ty.num t])
      (children : ∀ a ∈ args, Value C a) : Value C (.call f t args)

/-- Ordered original assignments followed by one complete expression. -/
inductive Body (C : Context) (t : Wasm.NumType) : List Fold.Term → List (Instr Loc) → Prop where
  | last {a} (h : Value C a) (result : a.type = t) : Body C t [a.term] [a.wax]
  | put k {a xs ws} (h : Value C a) (slot : C.locals[k.toNat]? = some ⟨.set, Ty.num a.type⟩)
      (tail : Body C t xs ws) :
      Body C t (.node (.localSet k) 0 [a.term] [] :: xs) (setWax k.toNat a.wax :: ws)

/-- Absolute slots written by the statement prefix, including repetitions. -/
def writes : List Fold.Term → List Nat
  | .node (.localSet k) _ _ _ :: xs => k.toNat :: writes xs
  | _ => []

/-- Type one hole-free instruction over operands in source order. -/
def combine (C : Context) : Wasm.Instr → List Operand → Option Operand
  | .intConst t b, [] => some (.int t b)
  | .floatConst t b, [] => some (.float t b)
  | .localGet k, [] => do
    let ⟨.set, .num t⟩ ← C.locals[k.toNat]? | none
    some (.get k t)
  | .intBinOp t o, [a, b] =>
    if a.type = .int t ∧ b.type = .int t then some (.ibin t o a b) else none
  | .floatBinOp t o, [a, b] =>
    if a.type = .float t ∧ b.type = .float t then some (.fbin t o a b) else none
  | .call f, args => do
    let d ← C.funcs[f.toNat]?
    let (ps, rs) ← funcOfDef? d
    let [.num t] := rs.toList | none
    if ps.toList = args.map (fun a => Ty.num a.type) then some (.call f t args) else none
  | _, _ => none

mutual
def infer (C : Context) : Fold.Term → Option Operand
  | .node i 0 xs [] => (inferArgs C xs).bind (combine C i)
  | _ => none

def inferArgs (C : Context) : List Fold.Term → Option (List Operand)
  | [] => some []
  | x :: xs => do
    let a ← infer C x
    let args ← inferArgs C xs
    some (a :: args)
end

def statements (C : Context) (t : Wasm.NumType) : List Fold.Term → Option (List (Instr Loc))
  | [] => none
  | [x] => do
    let a ← infer C x
    if a.type = t then some [a.wax] else none
  | .node (.localSet k) 0 [x] [] :: y :: ys => do
    let a ← infer C x
    if C.locals[k.toNat]? = some ⟨.set, Ty.num a.type⟩ then
      (statements C t (y :: ys)).map (setWax k.toNat a.wax :: ·)
    else none
  | _ => none

/-- The operand boundaries come from the production typed fold. -/
def read (C : Context) (t : Wasm.NumType) (code : List Wasm.Instr) :=
  let xs := Fold.fold Stack.oracle ⟨C, [], false⟩ code
  (statements C t xs).map (xs, ·)

/-- Select a definition by position. Calls inside it use absolute indices,
including any imported functions in the validation context. -/
def readFunc (m : Wasm.Module) (n : Nat) : Option (List Fold.Term × List (Instr Loc)) := do
  let f ← m.funcs[n]?
  let C ← Stack.moduleContext? m
  let s ← Stack.funcState? C f
  let some [.num t] := s.ctx.return_ | none
  read s.ctx t f.body

end Silmaril.Wasm.Wax.Full.Decompile.Param.NumericBody
