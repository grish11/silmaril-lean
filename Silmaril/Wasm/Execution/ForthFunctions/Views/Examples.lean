module

public import Silmaril.Wasm.Execution.ForthFunctions.Views.Thms
public import Silmaril.Wasm.Execution.ForthFunctions.Models.Checks
import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Views.Example

/-! # Strict implications between views of the same Wasm instance -/

public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Views

open Silmaril.Calculi.Forth.Institution Models

/-- Both linked modules admit inlining at every valid extension of their stores. -/
theorem inline_calculate (b : Bool) :
    (Model.concrete alphabet (exampleLink b)).Sat live
      (.eq Realization.word [.lit (.i32 10), .lit (.i64 20), .prim "pair"]) :=
  live_inline (Model.concrete alphabet (exampleLink b))
    (ws := [.lit (.i32 10), .lit (.i64 20), .prim "pair"]) "calculate" rfl

/-- A startup constant ceases to be correct once the mutable global changes. -/
theorem startup_not_live :
    (Model.concrete alphabet (exampleLink false)).Sat startup (.eq Realization.word constantPair) ∧
      ¬ (Model.concrete alphabet (exampleLink false)).Sat live (.eq Realization.word constantPair) :=
  Proofs.Wasm.Execution.ForthFunctions.Views.startup_not_live

/-- A global write preserves every input stack but changes the final store. -/
theorem stacks_not_startup :
    (Model.concrete alphabet (exampleLink false)).Sat startupStacks (.eq setFive []) ∧
      ¬ (Model.concrete alphabet (exampleLink false)).Sat startup (.eq setFive []) :=
  Proofs.Wasm.Execution.ForthFunctions.Views.stacks_not_startup

end Silmaril.Wasm.Execution.ForthFunctions.Views
