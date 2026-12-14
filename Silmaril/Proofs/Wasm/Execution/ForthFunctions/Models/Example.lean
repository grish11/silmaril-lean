module

public import Silmaril.Wasm.Execution.ForthFunctions.Models.Examples

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions.Models

open Silmaril.Wasm Silmaril.Wasm.Execution Silmaril.Wasm.Execution.ForthFunctions
open Silmaril.Wasm.Execution.ForthFunctions.Models Core SingleThreaded Silmaril.Calculi
open Silmaril.Wasm.Execution.ForthFunctions.Realization

theorem satisfies_implementation (b : Bool) :
    (publicModel b).Sat (observe operational) implementation := by
  apply Set.ext
  rintro ⟨xs, r⟩
  exact (exactly b (.inl rfl) xs r).trans (exactly b (.inr rfl) xs r).symm

private theorem constants (b : Bool) (xs : List Val) (r : Answer Empty) :
    operational (exampleLink b) [.lit (.i64 20), .lit (.i32 13)] xs r ↔
      r = .ok ⟨.i32 13 :: .i64 20 :: xs, ⟨(ready b).store, none⟩⟩ := by
  have run : operational (exampleLink b) [.lit (.i64 20), .lit (.i32 13)] xs
      (.ok ⟨.i32 13 :: .i64 20 :: xs, ⟨(ready b).store, none⟩⟩) :=
    ⟨3, .step .lit (.step .lit (.halt .done))⟩
  exact ⟨fun h => exec_unique (store_ok b) h run, fun h => h ▸ run⟩

theorem separates :
    (publicModel false).Sat (observe operational) addsThree ∧
      ¬(publicModel true).Sat (observe operational) addsThree := by
  constructor
  · apply Set.ext
    rintro ⟨xs, r⟩
    exact (exactly false (.inl rfl) xs r).trans (constants false xs r).symm
  · intro h
    have atWord : ([], expected true []) ∈ (publicModel true).behavior (observe operational) [.call ()] :=
      (exactly true (.inl rfl) _ _).mpr rfl
    have eq := (constants true [] _).mp (h.subset atWord)
    have different : (Val.i32 7 :: [Val.i64 20]) ≠ [Val.i32 13, Val.i64 20] := by decide
    exact different (congrArg (fun r => (finalState r).stack) eq)

end Silmaril.Proofs.Wasm.Execution.ForthFunctions.Models
