module

public import Silmaril.Languages.Python.Core.Closure.Try.Finally.Defs
public import Silmaril.Languages.Python.Core.Closure.Try.Thms

public section
namespace Silmaril.Proofs.Languages.Python.Core.Closure.Try.Finally

open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Try
open Silmaril.Languages.Python.Core.Closure.Try.Finally

variable {layout : Layout} {first second operand read : Type}
  {left : Operations layout first operand read} {right : Operations layout second operand read}
  {project : first → second} {leftGlobal : first → String → Value → first}
  {rightGlobal : second → String → Value → second}

private theorem root_project (cursor : Cursor layout operand) (env : first) (current : Completion) :
    mapReached project (routeExit.routeRoot cursor env current) = routeExit.routeRoot cursor (project env) current := by
  cases cursor <;> simp only [routeExit.routeRoot] <;> (try rfl)
  all_goals split <;> rfl

private theorem exit_project (cursor : Cursor layout operand) (env : first) (exit : Exit) :
    mapReached project (routeExit cursor env exit) = routeExit cursor (project env) exit := by
  cases cursor <;> simp only [routeExit] <;> (try rfl)
  all_goals split <;> first | rfl | exact root_project _ _ _

private theorem route_project (cursor : Cursor layout operand) (env : first) (current : Completion) :
    mapReached project (route cursor env current) = route cursor (project env) current :=
  exit_project cursor env (.complete current)

private theorem failure_project (cursor : Cursor layout operand) (env : first) (failure : Failure) :
    mapReached project (onFailure cursor env failure) = onFailure cursor (project env) failure := by
  cases failure <;> first | rfl | exact route_project cursor env (.error _)

private theorem advanceSuite_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (globals : ∀ env name value, project (leftGlobal env name value) = rightGlobal (project env) name value)
    (env : first) (cursor : Cursor layout operand) :
    mapReached project (advanceSuite left leftGlobal env cursor) =
      advanceSuite right rightGlobal (project env) cursor := by
  cases actions : cursor.actions with
  | nil => simpa only [advanceSuite, actions] using route_project (project := project) cursor env (.ok none)
  | cons head rest =>
    cases head with
    | action action =>
      simp only [advanceSuite, actions, ← step_project eval heaps write]
      cases step left cursor.active? env action with
      | ok => rfl
      | error failure reached => exact failure_project cursor reached failure
    | storeGlobal name source =>
      simp only [advanceSuite, actions, ← eval]
      cases left.eval env source with
      | ok value reached => simp [mapReached, globals]
      | error failure reached => exact failure_project cursor reached failure
    | ret source =>
      simp only [advanceSuite, actions, ← eval]
      cases left.eval env source with
      | ok value reached => exact route_project cursor reached (.ok (some value))
      | error failure reached => exact failure_project cursor reached failure
    | effect source =>
      simp only [advanceSuite, actions, ← eval]
      cases left.eval env source with
      | ok => rfl
      | error failure reached => exact failure_project cursor reached failure
    | branch test positive yes no =>
      simp only [advanceSuite, actions, ← eval]
      cases left.eval env test with
      | ok value reached =>
        simp only [mapReached, ← heaps]
        cases branchCondition (left.heap reached) positive value <;> rfl
      | error failure reached => exact failure_project cursor reached failure
    | each destination source freshList body otherwise =>
      simp only [advanceSuite, actions, ← eval]
      cases left.eval env source with
      | ok value reached =>
        simp only [mapReached, ← heaps]
        cases iterationItems? (left.heap reached) freshList value <;> rfl
      | error failure reached => exact failure_project cursor reached failure
    | protect => simp [advanceSuite, actions, mapReached]
    | break_ => simpa only [advanceSuite, actions] using exit_project cursor env .break_
    | continue_ => simpa only [advanceSuite, actions] using exit_project cursor env .continue_

theorem advance_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (globals : ∀ env name value, project (leftGlobal env name value) = rightGlobal (project env) name value)
    (env : first) (cursor : Cursor layout operand) :
    mapReached project (advance left leftGlobal env cursor) = advance right rightGlobal (project env) cursor := by
  cases cursor <;> try exact advanceSuite_project eval heaps write globals _ _
  case forNext destination remaining body otherwise outer =>
    cases remaining with
    | nil => rfl
    | cons item remaining =>
      simp only [advance, ← write]
      cases left.write env destination item with
      | ok => rfl
      | error failure => exact failure_project outer env failure
  case unwind pending outer => exact exit_project outer env pending

end Silmaril.Proofs.Languages.Python.Core.Closure.Try.Finally
