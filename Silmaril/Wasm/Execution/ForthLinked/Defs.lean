module

public import Silmaril.Wasm.Execution.ForthVM.Defs

/-! # A packed Forth interpreter linked to a Wasm dictionary

The word, entry and worker occupy function indices 0, 1 and 2 respectively.
Only the external leaf differs from the closed interpreter.
-/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthLinked

open ForthVM (Cell i32 i64)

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
