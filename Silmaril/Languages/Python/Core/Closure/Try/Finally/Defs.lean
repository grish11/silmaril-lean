module

public import Silmaril.Languages.Python.Core.Closure.Try.Defs

/-! A same-frame protected cursor for `finally` and single bare recovery.
It uses the checked protected-suite
operations for local/cell writes and assertions, and the caller's global
store. A pending return contains the evaluated value, not its operand. -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Try.Finally

inductive Step (layout : Layout) (operand : Type) where
  | action (action : Try.Action layout operand)
  | storeGlobal (name : String) (value : operand)
  | ret (value : operand)

abbrev Completion := Except RuntimeError (Option Value)

inductive Cursor (layout : Layout) (operand : Type) where
  | inBody (actions cleanup : List (Step layout operand))
  | inCleanup (pending : Completion) (actions : List (Step layout operand))
  | inRecover (actions handler otherwise : List (Step layout operand))
  | inHandler (active : RuntimeError) (actions : List (Step layout operand))
  | inElse (actions : List (Step layout operand))

variable {layout : Layout} {operand read environment : Type}

abbrev Progress (layout : Layout) (operand : Type) := Sum (Option Value) (Cursor layout operand)

def Cursor.actions : Cursor layout operand → List (Step layout operand)
  | .inBody body _ | .inCleanup _ body | .inRecover body _ _ | .inHandler _ body | .inElse body => body

def Cursor.active? : Cursor layout operand → Option RuntimeError
  | .inCleanup (.error error) _ | .inHandler error _ => some error
  | _ => none

def Cursor.resume (cursor : Cursor layout operand) (rest : List (Step layout operand)) : Cursor layout operand :=
  match cursor with
  | .inBody _ cleanup => .inBody rest cleanup
  | .inCleanup pending _ => .inCleanup pending rest
  | .inRecover _ handler otherwise => .inRecover rest handler otherwise
  | .inHandler error _ => .inHandler error rest
  | .inElse _ => .inElse rest

/-- Normal cleanup restores the original completion. A return or a Python
error from cleanup replaces it. No store is rolled back in either case. -/
def adjudicate (pending : Completion) : Completion → Completion
  | .ok none => pending
  | abrupt => abrupt

def route (cursor : Cursor layout operand) (reached : environment) (current : Completion) :
    EStateM.Result Failure environment (Progress layout operand) :=
  match cursor with
  | .inBody _ cleanup => .ok (.inr (.inCleanup current cleanup)) reached
  | .inCleanup pending _ =>
    match adjudicate pending current with
    | .ok result => .ok (.inl result) reached
    | .error error => .error (.defined error) reached
  | .inRecover _ handler otherwise =>
    match current with
    | .ok none => .ok (.inr (.inElse otherwise)) reached
    | .ok (some value) => .ok (.inl (some value)) reached
    | .error error => .ok (.inr (.inHandler error handler)) reached
  | .inHandler _ _ | .inElse _ =>
    match current with
    | .ok result => .ok (.inl result) reached
    | .error error => .error (.defined error) reached

def onFailure (cursor : Cursor layout operand) (reached : environment) :
    Failure → EStateM.Result Failure environment (Progress layout operand)
  | .defined error => route cursor reached (.error error)
  | fault => .error fault reached

/-- One action or completion transition. A fuel cutoff in either suite is
still a live cursor; it has not delivered a return or exception. -/
def advance (ops : Operations layout environment operand read)
    (writeGlobal : environment → String → Value → environment) (before : environment)
    (cursor : Cursor layout operand) : EStateM.Result Failure environment (Progress layout operand) :=
  match cursor.actions with
  | [] => route cursor before (.ok none)
  | .action action :: rest =>
    match Try.step ops cursor.active? before action with
    | .ok _ reached => .ok (.inr (cursor.resume rest)) reached
    | .error failure reached => onFailure cursor reached failure
  | .storeGlobal name source :: rest =>
    match ops.eval before source with
    | .ok value reached => .ok (.inr (cursor.resume rest)) (writeGlobal reached name value)
    | .error failure reached => onFailure cursor reached failure
  | .ret source :: _ =>
    match ops.eval before source with
    | .ok value reached => route cursor reached (.ok (some value))
    | .error failure reached => onFailure cursor reached failure

end Silmaril.Languages.Python.Core.Closure.Try.Finally
