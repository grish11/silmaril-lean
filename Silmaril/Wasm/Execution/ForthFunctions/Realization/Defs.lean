module

public import Silmaril.Wasm.Execution.ForthFunctions.Examples
public import Silmaril.Wasm.Execution.ForthFunctions.Typed.Defs

/-! # Realizing a typed Forth word as an exported Core function -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Realization

open Core SingleThreaded Validation Silmaril.Calculi
open Examples (library i32 i64 rules Program)

/-- Add a Wasm implementation of the Forth word to either dictionary module.
It pushes the same two constants and calls the module's implementation of "pair". -/
def moduleWithWord (subtract : Bool) : Wasm.Module :=
  let m := library subtract
  { m with
    types := m.types ++ [⟨[⟨true, [], .func ⟨[], [i64, i32]⟩⟩]⟩]
    funcs := m.funcs ++ [⟨⟨3⟩, [], [.intConst .i32 10, .intConst .i64 20, .call ⟨1⟩]⟩]
    exports := m.exports ++ [⟨"calculate", .func ⟨5⟩⟩] }

def input (b : Bool) : Entry.ModuleInput Empty := ⟨{}, moduleWithWord b, []⟩

theorem loaded (b : Bool) : (start? neverFail 100 (input b)).isSome := by
  cases b <;> decide +kernel

def ready (b : Bool) : Entry.Ready Empty := (start? neverFail 100 (input b)).get (loaded b)

def word : Program := [.call "calculate"]
def exported : Program := [.prim "calculate"]

def outputs : List Typed.Cell := [some Ty.i32, some Ty.i64]

def expected (b : Bool) (tail : List Val) : Answer Empty :=
  .ok ⟨.i32 (if b then 7 else 13) :: .i64 20 :: tail, ⟨(ready b).store, none⟩⟩

end Silmaril.Wasm.Execution.ForthFunctions.Realization
