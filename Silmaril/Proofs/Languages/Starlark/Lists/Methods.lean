module

public import Silmaril.Languages.Starlark.Lists.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Lists

theorem select_eq_of_selects {state : State} {selector : Attribute} {values : List Value}
    {out : Outcome Value} (ran : selector.Selects state values out) :
    selector.select values state = out := by
  cases ran with
  | append => rfl
  | @missing value noList =>
    cases value <;> first | rfl | exact (noList _ rfl).elim
  | malformed noSingle =>
    cases selector
    rcases values with _ | ⟨value, _ | ⟨_, _⟩⟩
    · rfl
    · exact (noSingle value rfl).elim
    · rfl

theorem selects_select (selector : Attribute) (state : State) (values : List Value) :
    selector.Selects state values (selector.select values state) := by
  cases selector
  rcases values with _ | ⟨value, _ | ⟨_, _⟩⟩
  · exact .malformed (by intro _ h; cases h)
  · cases value <;> first | exact .append _ | exact .missing (by intro _ h; cases h)
  · exact .malformed (by intro _ h; cases h)

theorem apply_eq_of_runs {op : ScalarOp} {args : Outcome (List Value)} {out : Outcome Value}
    (ran : op.Runs args out) : Outcome.resume args op.apply = out := by
  cases ran with
  | select selected =>
    simpa only [Outcome.resume, ScalarOp.apply] using select_eq_of_selects selected
  | _ => rfl

theorem runs_apply (op : ScalarOp) (args : Outcome (List Value)) :
    op.Runs args (Outcome.resume args op.apply) := by
  cases args with
  | error => exact .operandError
  | ok values state =>
    cases op with
    | unary => exact .unary _ _ _
    | binary => exact .binary _ _ _
    | select selector =>
      simpa only [Outcome.resume, ScalarOp.apply] using
        ScalarOp.Runs.select (selects_select selector state values)

theorem appendAt_eq_of_appends {state : State} {address : Address} {value : Value}
    {out : Outcome Value} (ran : Appends state address value out) : appendAt address value state = out := by
  cases ran with
  | dangling missing =>
    simp [appendAt, updateCell, listElements, projectCell, getCell, missing, bind, EStateM.bind]
  | @wrongKind cell found noList =>
    cases cell with
    | mk contents frozen =>
      cases contents <;> first
      | exact (noList _ rfl).elim
      | simp [appendAt, updateCell, listElements, projectCell, getCell, found, bind, EStateM.bind,
          throw] <;> rfl
  | frozen found =>
    simp [appendAt, updateCell, listElements, projectCell, getCell, editCell, found, bind, EStateM.bind,
      pure, EStateM.pure, fromExcept]
  | active found active =>
    simp [appendAt, updateCell, listElements, projectCell, getCell, editCell, found, active,
      bind, EStateM.bind, pure, EStateM.pure, fromExcept]
  | updated found idle =>
    simp [appendAt, updateCell, listElements, projectCell, getCell, editCell, found, idle,
      bind, EStateM.bind, pure, EStateM.pure, fromExcept, Contents.sameMutableKind]

theorem appends_appendAt (state : State) (address : Address) (value : Value) :
    Appends state address value (appendAt address value state) := by
  cases found : state.heap[address]? with
  | none => exact appendAt_eq_of_appends (.dangling found) ▸ Appends.dangling found
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases contents with
    | list elements =>
      cases frozen with
      | true => exact appendAt_eq_of_appends (.frozen found) ▸ Appends.frozen found
      | false =>
        by_cases active : address ∈ state.iterators
        · exact appendAt_eq_of_appends (.active found active) ▸ Appends.active found active
        · exact appendAt_eq_of_appends (.updated found active) ▸ Appends.updated found active
    | _ =>
      have ran := Appends.wrongKind (value := value) found (by intro _ h; cases h)
      exact appendAt_eq_of_appends ran ▸ ran

end Silmaril.Proofs.Languages.Starlark.Lists
