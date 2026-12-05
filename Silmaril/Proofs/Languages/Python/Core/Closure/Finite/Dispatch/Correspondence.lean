module

public import Silmaril.Languages.Python.Core.Closure.Finite.Dispatch.Defs
import Silmaril.Languages.Python.Core.Closure.Finite.Thms
import Silmaril.Languages.Python.Core.Closure.Thms
import Silmaril.Semantics.Operational.Environment.Finite.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Core.Closure.Finite.Dispatch

open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Finite
open Silmaril.Languages.Python.Core.Closure.Finite.Dispatch
open Silmaril.Semantics.Operational

variable {Body Continuation : Layout → Type} {layout : Layout}

theorem exists_codeRows_project_iff (table : Silmaril.Languages.Python.Core.Closure.Dispatch.CodeTable Body) :
    (∃ rows : CodeRows Body, rows.project = table) ↔ ∃ keys, Environment.SupportedBy table keys := by
  constructor
  · rintro ⟨rows, rfl⟩
    exact ⟨rows.keys, Environment.Finite.view_supported rows⟩
  · rintro ⟨keys, supported⟩
    exact ⟨Environment.Finite.encode table keys, Environment.Finite.view_encode supported⟩

theorem freshFrame_project (fn : Function) (heap : HeapTable) :
    (freshFrame fn heap).project = fn.freshFrame heap.project := by
  change ((heap.reserve fn.code.layout.owned).project, (fn.freshFrame heap.project).2) = _
  rw [heap.reserve_project]
  rfl

theorem writeArguments_project (writes : List (ParameterSlot layout × Value)) (before : Snapshot layout) :
    (writeArguments writes before).map Snapshot.project = Call.writeArguments writes before.project := by
  induction writes generalizing before with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨slot, value⟩ := pair
    have agrees := before.write_project slot.slot value
    change ((before.write slot.slot value).bind (writeArguments rest)).map Snapshot.project =
      (before.frame.write before.heap.project slot.slot value).bind (Call.writeArguments rest)
    rw [← agrees]
    cases before.write slot.slot value with
    | error failure => rfl
    | ok next => exact ih next

theorem bindPositional_project (parameters : Parameters layout) (arguments : List Value)
    (before : Snapshot layout) :
    (bindPositional parameters arguments before).map Snapshot.project =
      Call.bindPositional parameters arguments before.project := by
  by_cases arity : arguments.length = parameters.slots.length
  · simp [bindPositional, Call.bindPositional, arity, writeArguments_project]
  · simp [bindPositional, Call.bindPositional, arity, Except.map]

theorem enter_project (fn : Function) (parameters : Parameters fn.code.layout) (arguments : List Value)
    (heap : HeapTable) (caller : Call.Saved Continuation) (stack : List (Call.Saved Continuation)) :
    (enter fn parameters arguments heap).map
      (fun environment => ⟨environment.project, caller :: stack⟩) =
      Call.enter fn parameters arguments heap.project caller stack := by
  unfold enter Call.enter
  cases Call.firstDangling fn heap.project with
  | some identity => rfl
  | none =>
    rw [← freshFrame_project fn heap, ← bindPositional_project]
    cases bindPositional parameters arguments (freshFrame fn heap) <;> rfl

private theorem pack_project (heap : HeapTable) (items : List Silmaril.Languages.Python.Core.Module.TupleDispatch.Element) :
    let packed := packPositionals heap items
    (packed.1, packed.2.project) = heap.project.materializeFreshTuple items := by
  cases items with
  | nil => rfl
  | cons first rest =>
    have projected := HeapTable.write_project (heap.reserve 1) ⟨heap.next⟩ (.tuple (first :: rest))
    have wrote : (heap.project.reserve 1).write ⟨heap.next⟩ (.tuple (first :: rest)) =
        some (heap.project.allocate (.tuple (first :: rest))).2 := Heap.allocate_write _ _
    rw [HeapTable.reserve_project, wrote] at projected
    have fresh : (⟨heap.next⟩ : CellId).address < (heap.reserve 1).next := Nat.lt_succ_self _
    simp only [HeapTable.write, dite_eq_left fresh, Option.map_some, Option.some.injEq] at projected
    simp only [packPositionals, Heap.materializeFreshTuple]
    exact congrArg (fun state => (Value.tupleObject ⟨some heap.next, first :: rest⟩, state)) projected

private theorem prepare_project (fn : Function)
    (definition : Silmaril.Languages.Python.Core.Closure.Dispatch.Definition Body fn.code.layout)
    (arguments : List Value) (heap : HeapTable) :
    (Silmaril.Languages.Python.Core.Closure.Dispatch.prepareInputs HeapTable.project packPositionals fn definition arguments heap).map
      (fun (values, reached) => (values, reached.project)) =
      Silmaril.Languages.Python.Core.Closure.Dispatch.prepareInputs id Heap.materializeFreshTuple fn definition arguments heap.project := by
  simp only [Silmaril.Languages.Python.Core.Closure.Dispatch.prepareInputs, id_eq]
  cases Call.firstDangling fn heap.project with
  | some => rfl
  | none =>
    cases definition.collectPositionals with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      split
      · cases arguments.mapM Value.scalar? with
        | none => rfl
        | some scalars =>
          let items := scalars.map Silmaril.Languages.Python.Core.Module.TupleDispatch.Element.scalar
          change Except.map _ (.ok ([(packPositionals heap items).1], (packPositionals heap items).2)) =
            .ok ([(heap.project.materializeFreshTuple items).1], (heap.project.materializeFreshTuple items).2)
          exact congrArg (fun (p : Value × Heap) => Except.ok ([p.1], p.2)) (pack_project heap items)
      · rfl

private theorem bindDefinition_project (fn : Function)
    (definition : Silmaril.Languages.Python.Core.Closure.Dispatch.Definition Body fn.code.layout)
    (arguments : List Value) (heap : HeapTable) :
    (bindDefinition fn definition arguments heap).map Snapshot.project =
      Silmaril.Languages.Python.Core.Closure.Dispatch.bindDefinition fn definition arguments heap.project := by
  unfold bindDefinition Silmaril.Languages.Python.Core.Closure.Dispatch.bindDefinition
  rw [← prepare_project fn definition arguments heap]
  cases Silmaril.Languages.Python.Core.Closure.Dispatch.prepareInputs HeapTable.project packPositionals fn definition arguments heap with
  | error => rfl
  | ok inputs =>
    obtain ⟨values, reached⟩ := inputs
    exact (bindPositional_project definition.parameters values (freshFrame fn reached)).trans
      (congrArg (Call.bindPositional definition.parameters values) (freshFrame_project fn reached))

theorem dispatch_project (rows : CodeRows Body) (callee : Value) (arguments : List Value)
    (heap : HeapTable) (caller : Call.Saved Continuation) (stack : List (Call.Saved Continuation)) :
    (dispatch rows callee arguments heap caller stack).map Active.project =
      Silmaril.Languages.Python.Core.Closure.Dispatch.dispatch rows.project callee arguments heap.project caller stack := by
  cases callee with
  | function fn =>
    simp only [dispatch, Silmaril.Languages.Python.Core.Closure.Dispatch.dispatch]
    cases Silmaril.Languages.Python.Core.Closure.Dispatch.resolve rows.project fn.code with
    | error failure => rfl
    | ok definition =>
      simp only
      rw [← bindDefinition_project fn definition arguments heap]
      cases bindDefinition fn definition arguments heap <;> rfl
  | _ => rfl

theorem finish_project (heap : HeapTable) (stack : List (Call.Saved Continuation)) (result : Result) :
    (finish heap stack result).project = Call.finish heap.project stack result := by
  cases stack <;> rfl

end Silmaril.Proofs.Languages.Python.Core.Closure.Finite.Dispatch
