module

public import Silmaril.Wasm.Execution.ForthVM.Defs

/-! # A packed Forth interpreter linked to a Wasm dictionary

The word, entry and worker occupy function indices 0, 1 and 2 respectively.
Only the external leaf differs from the closed interpreter.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthLinked

open ForthVM (Cell Answer Stack i32 i64)

def wordSignature : RecType := ⟨[⟨true, [], .func ⟨[i32], [i32]⟩⟩]⟩

/-- With a nonempty stack, replace the top and leave the second cell and depth intact. -/
def applyWord : Expr :=
  ForthVM.advance ++ [.localGet ⟨1⟩, .call ⟨0⟩, .localGet ⟨2⟩, .localGet ⟨3⟩, .call ⟨2⟩]

/-- The empty case never calls the provider. -/
def external : Expr :=
  [.localGet ⟨3⟩, .if_ (.value i64) applyWord [.intConst .i64 (-2)]]

def entry : Func := ⟨⟨1⟩, [], ForthVM.entryBody ⟨2⟩⟩
def worker : Func := ⟨⟨2⟩, [], ForthVM.dispatchCode ⟨2⟩ external⟩

def module : Wasm.Module where
  types := wordSignature :: ForthVM.module.types
  imports := [⟨"dict", "word", .func ⟨0⟩⟩]
  funcs := [entry, worker]
  exports := [⟨"eval", .func ⟨1⟩⟩]

/-! ## The source language -/

/-- Capacity applies to the stack reached by an ordinary Forth instruction. -/
def accept : List Cell → ForthVM.Action
  | [] => .next .empty
  | [x] => .next (.one x)
  | [x, y] => .next (.two x y)
  | _ => .answer (-3)

/-- A single packed source instruction. For ordinary digits use Forth's
operational machine. Seven requests the supplied word. -/
def instruction (c : Cell) (st : Stack) : ForthVM.Action :=
  if c = 0 then .answer (ForthVM.encode (some (.ok st.cells)))
  else if ForthVM.digit c = 7 then .external
  else match ForthVM.machine.step ⟨[ForthVM.word (ForthVM.digit c)], st.cells, []⟩ with
    | .halt r => .answer (ForthVM.encode (some r))
    | .more q => accept q.stack

/-- A pure dictionary is useful when its actual Wasm invocation can be
realized without a store change. Inspect at most `n` digits. -/
def pureRun (word : Cell → Cell) : Nat → Cell → Stack → Answer
  | 0, _, st => ForthVM.encode (some (.ok st.cells))
  | n+1, c, st =>
    match instruction c st with
    | .answer v => v
    | .next t => pureRun word n (ForthVM.remaining c) t
    | .external =>
      match st with
      | .empty => -2
      | .one x => pureRun word n (ForthVM.remaining c) (.one (word x))
      | .two x y => pureRun word n (ForthVM.remaining c) (.two (word x) y)

def pureSpec (word : Cell → Cell) (code input : Cell) : Answer := pureRun word 8 code (.one input)

/-- Two sample dictionaries. Linking does not require either implementation. -/
inductive Example
  | inc | double
  deriving DecidableEq, Repr

def Example.apply : Example → Cell → Cell
  | .inc, x => x + 1
  | .double, x => x * 2

def Example.func (e : Example) : Func :=
  ⟨⟨0⟩, [], [.localGet ⟨0⟩] ++ match e with
    | .inc => [.intConst .i32 1, .intBinOp .i32 .add]
    | .double => [.intConst .i32 2, .intBinOp .i32 .mul]⟩

def Example.module (e : Example) : Wasm.Module where
  types := [wordSignature]
  funcs := [e.func]
  exports := [⟨"word", .func ⟨0⟩⟩]

end Silmaril.Wasm.Execution.ForthLinked
