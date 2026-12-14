module

public import Silmaril.Wasm.Execution.ForthFunctions.Models.Defs
public import Silmaril.Wasm.Execution.ForthFunctions.Realization.Thms
public import Silmaril.Wasm.Execution.ForthFunctions.Typed.Examples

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

def setFive : Examples.Program := [.lit (.i32 5), .prim "set"]
def constantPair : Examples.Program := [.lit (.i64 20), .lit (.i32 13)]

def addsThree : Forth.Institution.Sentence publicWords :=
  .eq [.call ()] [.lit (.i64 20), .lit (.i32 13)]

/-- A model with generated signatures and a fresh struct crossing two exports. -/
def gcLink : Linked String Empty :=
  exports neverFail (fun v => v != .i32 0) (n := 8) (input := Typed.Examples.input)
    (by constructor <;> simp [Typed.Examples.input])
    (ready := Typed.Examples.linked) (Option.some_get (by decide +kernel)).symm

abbrev gcModel := Forth.TypedInstitution.Model.concrete Linked.signature gcLink

/-- Both sides have the effect i32 → i32. The left side allocates. -/
def discardAllocation : Forth.TypedInstitution.Sentence .general gcLink.signature :=
  ⟨Typed.Examples.intShape, Typed.Examples.intShape,
    .le (Forth.TypedInstitution.generalArrow (Typed.Examples.typed []))
      (Forth.TypedInstitution.generalArrow .nil)⟩

end Silmaril.Wasm.Execution.ForthFunctions.Models
