module

public import Silmaril.Calculi.Forth.Defs
public import Silmaril.Wasm.Execution.Core.Runtime
public import Silmaril.Wasm.Execution.ForthVM.Bytes

/-! # A fixed Wasm interpreter for eight packed Forth words -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthVM

open Silmaril.Calculi

abbrev Cell := BitVec 32
abbrev Answer := BitVec 64

inductive Prim
  | skip | dup | drop | swap | add | sub | mul | unknown
  deriving DecidableEq, Repr

abbrev Code := Forth.Code Cell Empty Prim

/-- The abstract machine has an unbounded stack and wrapping integer cells. -/
def applyPrim : Prim → List Cell → Forth.Outcome Cell
  | .skip, xs => .ok xs
  | .dup, xs => Forth.StackOp.dup.apply xs
  | .drop, xs => Forth.StackOp.drop.apply xs
  | .swap, xs => Forth.StackOp.swap.apply xs
  | .add, y :: x :: xs => .ok ((x + y) :: xs)
  | .sub, y :: x :: xs => .ok ((x - y) :: xs)
  | .mul, y :: x :: xs => .ok ((x * y) :: xs)
  | .unknown, _ => .error .unknown
  | _, _ => .error .underflow

def machine : Forth.Machine Cell Empty Prim := ⟨Empty.elim, applyPrim, (· != 0)⟩

def digit (c : Cell) : Cell := c &&& 15
def remaining (c : Cell) : Cell := c >>> 4

/-- A zero inside a program skips one slot. High zero padding is omitted. -/
def word (d : Cell) : Forth.Word Cell Empty Prim :=
  if d = 0 then .prim .skip
  else if d = 1 then .prim .dup
  else if d = 2 then .prim .drop
  else if d = 3 then .prim .swap
  else if d = 4 then .prim .add
  else if d = 5 then .prim .sub
  else if d = 6 then .prim .mul
  else if d = 7 then .prim .unknown
  else .lit (d - 8)

def unpack : Nat → Cell → Code
  | 0, _ => []
  | n+1, c => if c = 0 then [] else word (digit c) :: unpack n (remaining c)

abbrev State := Forth.State Cell Empty Prim

/-- The original machine reaches a halt, possibly a fault, without
visiting a stack deeper than two cells. -/
inductive Fits : State → Prop where
  | halt {q r} : q.stack.length ≤ 2 → machine.step q = .halt r → Fits q
  | more {q q'} : q.stack.length ≤ 2 → machine.step q = .more q' → Fits q' → Fits q

/-- Capacity is checked at every reached stack, including the final one.
There are no calls or branches over the empty name alphabet. -/
def bounded : Code → List Cell → Option (Forth.Outcome Cell)
  | [], xs => if xs.length ≤ 2 then some (.ok xs) else none
  | i :: is, xs =>
    if xs.length ≤ 2 then
      match machine.step ⟨i :: is, xs, []⟩ with
      | .more next => bounded is next.stack
      | .halt r => some r
    else none

/-- Successful cells are unsigned. Refusals are negative signed i64 values. -/
def encode : Option (Forth.Outcome Cell) → Answer
  | some (.ok [x]) => x.setWidth 64
  | some (.ok _) => -4
  | none => -3
  | some (.error .underflow) => -2
  | some (.error _) => -1

def spec (code input : Cell) : Answer := encode (bounded (unpack 8 code) [input])

/-! ## The Wasm program

These builders describe only the fixed worker body. The program argument
is read at runtime by local.get, mask, shift, comparisons and recursive calls.
Worker parameters are the remaining code, top, second cell and depth.
-/

def i32 : ValType := .num (.int .i32)
def i64 : ValType := .num (.int .i64)

inductive Operand
  | code | top | second | depth | digit | literal | sum | difference | product

def Operand.emit : Operand → Expr
  | .code => [.localGet ⟨0⟩]
  | .top => [.localGet ⟨1⟩]
  | .second => [.localGet ⟨2⟩]
  | .depth => [.localGet ⟨3⟩]
  | .digit => [.localGet ⟨0⟩, .intConst .i32 15, .intBinOp .i32 .and]
  | .literal => [.localGet ⟨0⟩, .intConst .i32 15, .intBinOp .i32 .and,
      .intConst .i32 8, .intBinOp .i32 .sub]
  | .sum => [.localGet ⟨2⟩, .localGet ⟨1⟩, .intBinOp .i32 .add]
  | .difference => [.localGet ⟨2⟩, .localGet ⟨1⟩, .intBinOp .i32 .sub]
  | .product => [.localGet ⟨2⟩, .localGet ⟨1⟩, .intBinOp .i32 .mul]

inductive Dispatch
  | test (v : Operand) (k : Cell) (yes no : Dispatch)
  | value
  | external
  | refuse (err : Answer)
  | skip
  | empty
  | one (x : Operand)
  | two (x y : Operand)

def advance : Expr := [.localGet ⟨0⟩, .intConst .i32 4, .intBinOp .i32 (.shr .unsigned)]

def Dispatch.emit (idx : FuncIdx) (ext : Expr) : Dispatch → Expr
  | .test v k yes no =>
    v.emit ++ [.intConst .i32 k, .intRelOp .i32 .eq, .if_ (.value i64) (yes.emit idx ext) (no.emit idx ext)]
  | .value => [.localGet ⟨1⟩, .convert (.extend .unsigned)]
  | .external => ext
  | .refuse err => [.intConst .i64 err]
  | .skip => advance ++ [.localGet ⟨1⟩, .localGet ⟨2⟩, .localGet ⟨3⟩, .call idx]
  | .empty => advance ++ [.intConst .i32 0, .intConst .i32 0, .intConst .i32 0, .call idx]
  | .one x => advance ++ x.emit ++ [.intConst .i32 0, .intConst .i32 1, .call idx]
  | .two x y => advance ++ x.emit ++ y.emit ++ [.intConst .i32 2, .call idx]

/-- Depth guards precede the recursive call. Each call consumes one digit. -/
def dispatch : Dispatch :=
  let short := Dispatch.refuse (-2)
  let full := Dispatch.refuse (-3)
  let pair := fun body => Dispatch.test .depth 2 body short
  .test .code 0 (.test .depth 1 .value (.refuse (-4))) <|
  .test .digit 0 .skip <|
  .test .digit 1 (.test .depth 0 short (.test .depth 1 (.two .top .top) full)) <|
  .test .digit 2 (.test .depth 0 short (.test .depth 1 .empty (.one .second))) <|
  .test .digit 3 (pair (.two .second .top)) <|
  .test .digit 4 (pair (.one .sum)) <|
  .test .digit 5 (pair (.one .difference)) <|
  .test .digit 6 (pair (.one .product)) <|
  .test .digit 7 .external <|
  .test .depth 2 full (.test .depth 0 (.one .literal) (.two .literal .top))

def dispatchCode (idx : FuncIdx) (ext : Expr) : Expr := dispatch.emit idx ext

def entryBody (idx : FuncIdx) : Expr :=
  [.localGet ⟨0⟩, .localGet ⟨1⟩, .intConst .i32 0, .intConst .i32 1, .call idx]

def entry : Func := ⟨⟨0⟩, [], entryBody ⟨1⟩⟩

def worker : Func := ⟨⟨1⟩, [], dispatchCode ⟨1⟩ [.intConst .i64 (-1)]⟩

def module : Wasm.Module where
  types := [⟨[⟨true, [], .func ⟨[i32, i32], [i64]⟩⟩]⟩,
            ⟨[⟨true, [], .func ⟨[i32, i32, i32, i32], [i64]⟩⟩]⟩]
  funcs := [entry, worker]
  exports := [⟨"eval", .func ⟨0⟩⟩]

/-! ## Dispatch interface for interpreters with a different opcode 7 -/

inductive Stack
  | empty
  | one (x : Cell)
  | two (x y : Cell)
  deriving DecidableEq, Repr

def Stack.cells : Stack → List Cell
  | .empty => []
  | .one x => [x]
  | .two x y => [x, y]

def Stack.top : Stack → Cell
  | .empty => 0
  | .one x | .two x _ => x

def Stack.second : Stack → Cell
  | .two _ y => y
  | _ => 0

def Stack.depth : Stack → Cell
  | .empty => 0
  | .one _ => 1
  | .two .. => 2

def args (c : Cell) (st : Stack) : List Core.Val :=
  [.i32 c, .i32 st.top, .i32 st.second, .i32 st.depth]

inductive Action
  | answer (v : Answer)
  | next (st : Stack)
  | external
  deriving DecidableEq, Repr

def Operand.read (c : Cell) (st : Stack) : Operand → Cell
  | .code => c
  | .top => st.top
  | .second => st.second
  | .depth => st.depth
  | .digit => ForthVM.digit c
  | .literal => ForthVM.digit c - 8
  | .sum => st.second + st.top
  | .difference => st.second - st.top
  | .product => st.second * st.top

def Dispatch.select (c : Cell) (st : Stack) : Dispatch → Action
  | .test v k yes no =>
    if v.read c st = k then yes.select c st else no.select c st
  | .value => .answer (st.top.setWidth 64)
  | .external => .external
  | .refuse err => .answer err
  | .skip => .next st
  | .empty => .next .empty
  | .one x => .next (.one (x.read c st))
  | .two x y => .next (.two (x.read c st) (y.read c st))

def action (c : Cell) (st : Stack) : Action := dispatch.select c st

/-- Core code still to be executed at the selected leaf. -/
def resume (idx : FuncIdx) (ext : Expr) (c : Cell) : Action → List Core.Admin
  | .answer v => [.plain (.intConst .i64 v)]
  | .next st => Core.vals (args (remaining c) st) ++ [.plain (.call idx)]
  | .external => Core.expression ext

end Silmaril.Wasm.Execution.ForthVM
