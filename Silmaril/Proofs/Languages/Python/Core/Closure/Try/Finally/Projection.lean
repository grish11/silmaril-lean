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

private theorem route_project (cursor : Cursor layout operand) (env : first) (current : Completion) :
    mapReached project (route cursor env current) = route cursor (project env) current := by
  cases cursor with
  | inBody => rfl
  | inCleanup pending actions =>
    cases selected : adjudicate pending current <;> simp [route, mapReached, selected]
  | inRecover => cases current with
    | ok result => cases result <;> rfl
    | error => rfl
  | inHandler | inElse => cases current <;> rfl

private theorem failure_project (cursor : Cursor layout operand) (env : first) (failure : Failure) :
    mapReached project (onFailure cursor env failure) = onFailure cursor (project env) failure := by
  cases failure <;> first | rfl | exact route_project cursor env (.error _)

theorem advance_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (globals : ∀ env name value, project (leftGlobal env name value) = rightGlobal (project env) name value)
    (env : first) (cursor : Cursor layout operand) :
    mapReached project (advance left leftGlobal env cursor) = advance right rightGlobal (project env) cursor := by
  cases actions : cursor.actions with
  | nil => simpa only [advance, actions] using route_project (project := project) cursor env (.ok none)
  | cons head rest =>
    cases head with
    | action action =>
      simp only [advance, actions, ← step_project eval heaps write]
      cases step left cursor.active? env action with
      | ok => rfl
      | error failure reached => exact failure_project cursor reached failure
    | storeGlobal name source =>
      simp only [advance, actions, ← eval]
      cases left.eval env source with
      | ok value reached => simp [mapReached, globals]
      | error failure reached => exact failure_project cursor reached failure
    | ret source =>
      simp only [advance, actions, ← eval]
      cases left.eval env source with
      | ok value reached => exact route_project cursor reached (.ok (some value))
      | error failure reached => exact failure_project cursor reached failure

end Silmaril.Proofs.Languages.Python.Core.Closure.Try.Finally
