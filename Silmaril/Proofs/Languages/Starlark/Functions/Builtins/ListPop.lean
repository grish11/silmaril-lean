module

public import Silmaril.Languages.Starlark.Functions.Builtins.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem index_eq {length : Nat} {index : Option Value} {out : Except Error (Fin length)}
    (ran : ListPopIndices length index out) : listPopIndex length index = out := by
  cases ran with
  | last => rfl
  | notInt excluded =>
    rename_i value
    cases value with
    | scalar value => cases value <;> first | exact (excluded _ rfl).elim | rfl
    | _ => rfl
  | overflow invalid => simp [listPopIndex, invalid]
  | explicit valid => simp [listPopIndex, valid]

private theorem index_run (length : Nat) (index : Option Value) :
    ListPopIndices length index (listPopIndex length index) := by
  cases index with
  | none => exact .last
  | some value =>
    cases value with
    | scalar value =>
      cases value with
      | int n =>
        by_cases fits : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807
        · simpa only [listPopIndex, ite_eq_left fits] using (ListPopIndices.explicit (length := length) fits)
        · simpa only [listPopIndex, ite_eq_right fits] using (ListPopIndices.overflow (length := length) fits)
      | _ => exact .notInt (by intro _ same; cases same)
    | _ => exact .notInt (by intro _ same; cases same)

private theorem pop_eq {state : State} {address : Address} {index : Option Value} {out : Outcome Value}
    (ran : ListPops state address index out) : popListAt address index state = out := by
  cases ran with
  | dangling read =>
    simp [popListAt, listElements, projectCell, getCell, read, bind, EStateM.bind]
  | @wrongKind cell read notList =>
    obtain ⟨contents, frozen⟩ := cell
    cases contents <;> first
    | exact (notList _ rfl).elim
    | simp [popListAt, listElements, projectCell, getCell, read, bind, EStateM.bind, throw] <;> rfl
  | badIndex read resolved =>
    simp [popListAt, listElements, projectCell, getCell, read, index_eq resolved, fromExcept,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl
  | frozen read resolved =>
    simp [popListAt, listElements, projectCell, getCell, read, index_eq resolved, fromExcept, editList,
      editCell, bind, EStateM.bind, pure, EStateM.pure]
  | active read resolved active =>
    simp [popListAt, listElements, projectCell, getCell, read, index_eq resolved, fromExcept, editList,
      editCell, active, bind, EStateM.bind, pure, EStateM.pure]
  | removed read resolved idle =>
    simp [popListAt, listElements, projectCell, getCell, read, index_eq resolved, fromExcept, editList,
      editCell, idle, bind, EStateM.bind, pure, EStateM.pure, Contents.sameMutableKind,
      List.eraseIdx_eq_take_drop_succ] <;> rfl

theorem listPops_iff_popListAt (state : State) (address : Address) (index : Option Value) (out : Outcome Value) :
    ListPops state address index out ↔ popListAt address index state = out := by
  refine ⟨pop_eq, fun equal => ?_⟩
  rw [← equal]
  have exactPop (result : Outcome Value) (ran : ListPops state address index result) := pop_eq ran ▸ ran
  cases read : state.heap[address]? with
  | none => exact exactPop _ (.dangling read)
  | some cell =>
    obtain ⟨contents, frozen⟩ := cell
    cases contents with
    | list fields =>
      have resolution := index_run fields.length index
      cases resolved : listPopIndex fields.length index with
      | error => exact exactPop _ (.badIndex read (resolved ▸ resolution))
      | ok =>
        have found := resolved ▸ resolution
        cases frozen with
        | true => exact exactPop _ (.frozen read found)
        | false =>
          by_cases active : address ∈ state.iterators
          · exact exactPop _ (.active read found active)
          · exact exactPop _ (.removed read found active)
    | _ => exact exactPop _ (.wrongKind read (by intro _ same; cases same))

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
