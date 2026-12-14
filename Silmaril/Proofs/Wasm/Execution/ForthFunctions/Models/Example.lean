module

public import Silmaril.Wasm.Execution.ForthFunctions.Models.Examples
import Silmaril.Wasm.Verify.Kernel.Defs
import Silmaril.Wasm.Execution.ForthFunctions.Models.Thms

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

private theorem allocates :
    ∃ r, operational gcLink Typed.Examples.program [.i32 42] r ∧ (finalState r).world.store.structs.length = 1 := by
  have h := Typed.Examples.roundTrip
  unfold Typed.Examples.observe at h
  generalize hr : run? Typed.Examples.rules neverFail Typed.Examples.linked 16 100
    Typed.Examples.program [.i32 42] = result at h
  cases result with
  | none => cases h
  | some res =>
    cases res with
    | inr _ => cases h
    | inl r =>
      refine ⟨r, (exec_iff gcLink.valid).mpr ⟨16, 100, hr⟩, ?_⟩
      exact congrArg (fun x => x.2.1) (Option.some.inj h)

theorem cannot_discard_allocation : ¬gcModel.Sat (typed .general operational) discardAllocation := by
  intro h
  simp only [gcModel, discardAllocation, Forth.TypedInstitution.Model.Sat,
    Silmaril.Logic.Institution.Observational.Sentence.Holds, Forth.TypedInstitution.Model.behavior_concrete] at h
  obtain ⟨r, hr, count⟩ := allocates
  have fit : Forth.Typed.Fits gcLink.signature.spec Typed.Examples.intShape [.i32 42] :=
    .cons (.num _) .nil
  have empty : operational gcLink [] [.i32 42] r := (h (a := ([.i32 42], r)) ⟨fit, hr⟩).2
  have skip : operational gcLink [] [.i32 42] (.ok (gcLink.initial [.i32 42])) := ⟨1, .halt .done⟩
  rw [exec_unique gcLink.valid empty skip] at count
  have zero : gcLink.ready.store.structs.length = 0 := by decide +kernel
  exact Nat.zero_ne_one (zero.symm.trans count)

private def updated (x : BitVec 32) : Answer Empty :=
  .ok ⟨[.i32 x, .i64 20], ⟨(ready false).store.setGlobal 1 (.i32 5), none⟩⟩

theorem not_prefix_congruence :
    let obs := (observe operational).behavior (exampleLink false)
    obs Realization.word = obs constantPair ∧
      obs (setFive ++ Realization.word) ≠ obs (setFive ++ constantPair) := by
  refine ⟨separates.1, ?_⟩
  intro eq
  have hw : operational (exampleLink false) (setFive ++ word) [] (updated 15) := by
    rw [operational_eq_computed]
    exact ⟨8, 100, by kernel_rfl⟩
  have hc : operational (exampleLink false) (setFive ++ constantPair) [] (updated 13) := by
    rw [operational_eq_computed]
    exact ⟨5, 100, by kernel_rfl⟩
  have hx : ([], updated 15) ∈ (observe operational).behavior (exampleLink false) (setFive ++ word) := hw
  rw [eq] at hx
  have different : [Val.i32 15, Val.i64 20] ≠ [Val.i32 13, Val.i64 20] := by decide
  exact different (congrArg (fun r => (finalState r).stack) (exec_unique (store_ok false) hx hc))

end Silmaril.Proofs.Wasm.Execution.ForthFunctions.Models
