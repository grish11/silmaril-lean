module

public import Silmaril.Wasm.Execution.ForthFunctions.Models.Defs
public import Silmaril.Wasm.Execution.ForthFunctions.Realization.Thms

/-! # A public word and its Wasm realization -/

@[expose] public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Models

open Core SingleThreaded Silmaril.Calculi
open Realization (ready word exported outputs)

/-- One public word and one public primitive. The module chooses the
implementation, and the name map hides the private "pair" primitive. -/
def publicWords : Forth.Alphabet := ⟨Val, Unit, Unit⟩

def exampleLink (b : Bool) : Linked String Empty where
  oracle := neverFail
  ready := ready b
  valid := Realization.store_ok b
  rules := Examples.rules
  calls _ := none
  typed _ _ impossible := by cases impossible

def publicModel (b : Bool) : Forth.Institution.Model publicWords (@alphabet String Empty) :=
  ⟨exampleLink b, ⟨id, fun _ => "calculate", fun _ => "calculate"⟩⟩

def implementation : Forth.Institution.Sentence publicWords :=
  .eq [.call ()] [.prim ()]

def addsThree : Forth.Institution.Sentence publicWords :=
  .eq [.call ()] [.lit (.i64 20), .lit (.i32 13)]

end Silmaril.Wasm.Execution.ForthFunctions.Models
