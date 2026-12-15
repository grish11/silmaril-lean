module

public import Silmaril.Wasm.Execution.ForthFunctions.Views.Thms
public import Silmaril.Wasm.Execution.ForthFunctions.Models.Checks
import Silmaril.Wasm.Verify.Kernel.Defs

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions.Views

open Silmaril.Wasm Silmaril.Wasm.Execution Silmaril.Wasm.Execution.ForthFunctions
open Silmaril.Wasm.Execution.ForthFunctions.Views Models Core
open Silmaril.Calculi Forth.Institution

local notation "M" => Model.concrete alphabet (exampleLink false)

theorem startup_not_live :
    (M).Sat startup (.eq Realization.word constantPair) ∧
      ¬ (M).Sat live (.eq Realization.word constantPair) := by
  obtain ⟨same, diff⟩ := not_prefix_congruence
  constructor
  · apply (startup_sat_iff M _).mpr
    rw [← operational_eq_computed]
    exact same
  · intro eq
    have h := live_eq_append M (p := setFive) (p' := setFive) rfl eq
    have lifted := (startup_sat_iff M _).mp (live_implies_startup M h)
    rw [← operational_eq_computed] at lifted
    exact diff lifted

private def code (write : Bool) : Examples.Program := if write then setFive else []

private def result (write : Bool) (xs : List Val) : Answer Empty :=
  let s := (Realization.ready false).store
  .ok ⟨xs, ⟨if write then s.setGlobal 1 (.i32 5) else s, none⟩⟩

private theorem complete (write : Bool) (xs : List Val) (r : Answer Empty) :
    computed (exampleLink false) (code write) xs r ↔ r = result write xs := by
  have run : computed (exampleLink false) (code write) xs (result write xs) :=
    ⟨3, 100, by cases write <;> kernel_rfl⟩
  rw [← operational_eq_computed] at run ⊢
  exact ⟨fun h => exec_unique (exampleLink false).valid h run, fun e => e ▸ run⟩

private theorem projected (write : Bool) :
    (M).behavior startupStacks (code write) = {io | io.2 = .ok io.1} := by
  refine (Model.behavior_concrete startupStacks (exampleLink false) (code write)).trans ?_
  apply Set.ext
  rintro ⟨xs, out⟩
  constructor
  · rintro ⟨⟨ys, r⟩, h, eq⟩
    obtain rfl := (complete write ys r).mp h
    cases eq
    rfl
  · intro h
    exact ⟨(xs, result write xs), (complete write xs _).mpr rfl, Prod.ext rfl h.symm⟩

theorem stacks_not_startup :
    (M).Sat startupStacks (.eq setFive []) ∧ ¬ (M).Sat startup (.eq setFive []) := by
  refine ⟨(projected true).trans (projected false).symm, ?_⟩
  intro h
  have eq := (startup_sat_iff M _).mp h
  have write : ([], result true []) ∈ (M).behavior (observe computed) setFive :=
    (complete true [] _).mpr rfl
  have same := (complete false [] _).mp (eq.subset write)
  have diff : (finalState (result true [])).world.store.globals[1]? ≠
      (finalState (result false [])).world.store.globals[1]? := by decide +kernel
  exact diff (congrArg (fun a => (finalState a).world.store.globals[1]?) same)

end Silmaril.Proofs.Wasm.Execution.ForthFunctions.Views
