module

public import Silmaril.Languages.Starlark.Functions.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions

open Silmaril.Languages.Starlark (AugmentedOp)
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (Flow)

theorem finishesIndexAugment_iff (target index : Value) (op : AugmentedOp) (previous : Value)
    (rhs : Outcome Value) (out : Outcome Flow) :
    FinishesIndexAugment target index op previous rhs out ↔ finishIndexAugment target index op previous rhs = out := by
  constructor
  · intro ran
    cases ran with
    | rhsFault => rfl
    | ordinary dispatch => simp only [finishIndexAugment, Outcome.resume, applyIndexedAugment, dispatch]
    | union dispatch ran =>
      simp only [finishIndexAugment, Outcome.resume, applyIndexedAugment, dispatch, (GoSet.unions_iff ..).mp ran]
  · rintro rfl
    cases rhs with
    | error => exact .rhsFault
    | ok value state =>
      cases dispatch : indexedUnionOperands target op previous value with
      | none => simpa only [finishIndexAugment, Outcome.resume, applyIndexedAugment, dispatch] using
          (FinishesIndexAugment.ordinary (index := index) (state := state) dispatch)
      | some pair =>
        obtain ⟨left, right⟩ := pair
        simpa only [finishIndexAugment, Outcome.resume, applyIndexedAugment, dispatch] using
          (FinishesIndexAugment.union (index := index) dispatch ((GoSet.unions_iff state left _ _).mpr rfl))

theorem finishIndexUnion_after_plan (receiver left right : Address) (index : Value) (reached : State) :
    finishIndexAugment (.list receiver) index .bitOr (.set left) (.ok (.set right) reached) =
      match GoSet.planUnion reached.heap left (some (.set right)) with
      | .error error => .error error reached
      | .ok members =>
        let allocated : State := { reached with heap := reached.heap.push ⟨.set members, false⟩ }
        Outcome.resume (writeIndex (.list receiver) index (.set reached.heap.size) allocated) fun _ => pure .next := by
  cases plan : GoSet.planUnion reached.heap left (some (.set right)) <;>
    simp only [finishIndexAugment, Outcome.resume, applyIndexedAugment, indexedUnionOperands, GoSet.unionAt, plan]

end Silmaril.Proofs.Languages.Starlark.Functions
