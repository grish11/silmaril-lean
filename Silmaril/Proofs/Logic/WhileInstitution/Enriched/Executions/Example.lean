module

import Silmaril.Logic.WhileInstitution.Enriched.Executions.Thms
import Silmaril.Logic.WhileInstitution.Support.Thms

/-! # Two unordered writes of byte literals under signature extension -/

namespace Silmaril.Proofs.Logic.WhileInstitution.Enriched.Example

open CategoryTheory Silmaril.Semantics.While
open Silmaril.Logic.WhileInstitution.Signatures (parallelPrograms fixed)
open Silmaril.Logic.WhileInstitution Silmaril.Logic.WhileInstitution.Enriched

abbrev programs := parallelPrograms (𝟭 Type) UInt8 (fixed Type Empty)
abbrev Bytes := UInt8 × UInt8

variable {N R : Type}

/-- The fragment observes the two written bytes in left and right branch order. -/
def writes (x y : N) (b c : UInt8) : Run Bool N Bytes where
  accesses := {
    Event := Bool
    thread := id
    kind := fun _ => .write
    resource := fun e => if e then y else x
    before := fun _ _ => False
    irrefl := fun _ h => h
    trans := fun h _ => h }
  outcomes := {(b, c)}

theorem writes_rename (g : N → R) (x y : N) (b c : UInt8) :
    (writes x y b c).rename g = writes (g x) (g y) b c := by
  simp [Run.rename, writes, Effects.Execution.rename, Function.comp_def, apply_ite]

def literal : PProgram N UInt8 Empty → Option (N × UInt8)
  | .atom (.assign x (.val b)) => some (x, b)
  | _ => none

/-- Admit one unordered pair for a fork of literal writes. All other syntax has no runs. -/
def runs : PProgram N UInt8 Empty → Set (Run Bool N Bytes)
  | .par l r =>
    match literal l, literal r with
    | some (x, b), some (y, c) => {writes x y b c}
    | _, _ => ∅
  | _ => ∅

theorem literal_map (g : N → R) (p : PProgram N UInt8 Empty) :
    literal (p.map (Atom.map g id) (BExpr.map g)) =
      (literal p).map (Prod.map g id) := by
  cases p <;> try rfl
  case atom a =>
    cases a with
    | extra e => exact e.elim
    | assign x e => cases e <;> rfl

theorem runs_map (g : N → R) (p : PProgram N UInt8 Empty) :
    runs (p.map (Atom.map g id) (BExpr.map g)) = Run.rename g '' runs p := by
  cases p <;> simp only [Syntax.PCmd.map, runs, Set.image_empty, literal_map]
  case par l r =>
    cases literal l <;> cases literal r <;> simp [writes_rename]

def fork (x y : N) : PProgram N UInt8 Empty :=
  .par (.atom (.assign x (.val 7))) (.atom (.assign y (.val 9)))

def model (N : Type) : Model (PProgram N UInt8 Empty) N Bytes :=
  parModel Empty.elim runs

theorem fork_outcomes (x y : N) : (model N).outcomes (fork x y) = {(7, 9)} := by
  ext
  simp [model, parModel, ofRuns, fork, runs, literal, writes]

theorem fork_race (x y z : N) :
    z ∈ (model N).names (fork x y) .mayRace ↔ x = z ∧ y = z := by
  simp [model, parModel, ofRuns, Effects.MayRace, fork, runs, literal, writes,
    Effects.Execution.Race, Effects.Execution.Concurrent, Effects.Execution.Conflict,
    Effects.Kind.clashes, Bool.exists_bool, and_comm]

/-- The static warning is exact for this pair of unordered literal writes. -/
theorem fork_warning_iff_race (x y z : N) :
    z ∈ (model N).names (fork x y) .warning ↔ z ∈ (model N).names (fork x y) .mayRace := by
  rw [fork_race]
  simp only [model, parModel, ofRuns, Set.mem_ofPred_eq, fork, Support.summarizePar,
    Syntax.PCmd.fold, Function.comp_apply, Support.Summary.warns_fork,
    Support.Summary.not_warns_leaf, or_false]
  simp [Support.Summary.leaf, Support.Conflict, Support.atomAccesses, Support.valueReads, eq_comm]

theorem fork_must_write (x y : N) :
    (model N).names (fork x y) (.must .write) = {x, y} := by
  ext z
  simp [model, parModel, ofRuns, Effects.Must, fork, runs, literal, writes,
    Effects.Execution.Accesses, Bool.exists_bool, eq_comm]

/-- The target has the fresh name `none`. -/
def extend : Bool ⟶ Option Bool := ↾some

theorem reduct_extend :
    (plain programs (𝟭 Type) Bytes).reduct extend (model (Option Bool)) = model Bool := by
  exact parModel_reduct (𝟭 Type) UInt8 (fixed Type Empty) extend (fun _ _ => Option.some.inj)
    Empty.elim Empty.elim (fun e => Empty.elim e) runs runs (runs_map some)

theorem transport (φ : Sentence (PProgram Bool UInt8 Empty) Bool) :
    (model (Option Bool)).Holds ((plain programs (𝟭 Type) Bytes).map extend φ) ↔
      (model Bool).Holds φ :=
  holds_map_of_pull_eq (programs.map extend) some _ _ reduct_extend φ

/-- Equal observed bytes do not determine races, even after transport. -/
theorem transported_comparison_and_races :
    let lift := (plain programs (𝟭 Type) Bytes).map extend
    let target := model (Option Bool)
    let a := fork false false
    let b := fork false true
    target.Holds (lift (.compare (.eq a b))) ∧
      target.Holds (lift (.all a .mayRace {false})) ∧
      target.Holds (lift (.disjoint b .mayRace Set.univ)) := by
  dsimp only
  refine ⟨(transport _).2 ?_, (transport _).2 ?_, (transport _).2 ?_⟩
  · exact (fork_outcomes ..).trans (fork_outcomes ..).symm
  · exact (holds_singleton ..).2 ((fork_race ..).2 ⟨rfl, rfl⟩)
  · intro z _ hz
    obtain ⟨h, h'⟩ := (fork_race ..).mp hz
    exact Bool.false_ne_true (h.trans h'.symm)

end Silmaril.Proofs.Logic.WhileInstitution.Enriched.Example
