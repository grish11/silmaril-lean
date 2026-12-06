module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Thms

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedCallback

open Core.Closure (Function Heap RuntimeError Value)
open Core.Closure.Executor (CodeTable Event Fault)
open Core.Closure.Finite.Executor (CodeRows)
open Core.Module.Functions (Session)
open SelectedTupleEquality (Active Stop)

theorem refusesSubstitution (lookup : String → Except Stop Value) (table : CodeTable)
    (published changed : Function) (site : Site) (diagnostic : Option String) (value : Core.Closure.ExceptionClass)
    {args : List Value} (expected : lookup site.expected = .ok (.exceptionClass value))
    (callback : lookup site.callback = .ok (.function changed))
    (actuals : site.actuals.mapM (readActual lookup) = .ok args)
    (different : changed ≠ published) :
    select lookup table published site diagnostic = .error .unsupported := by
  simp [select, expected, callback, actuals, different, bind, Except.bind, throw]
  rfl

theorem returned (selected : Selected) (heap : Heap) (value : Value) :
    selected.settle heap (.ok value) =
      .error (.defined (selected.diagnostic.elim .assertionError
        (Core.Closure.assertFailError ∘ Core.Text.ofString))) heap := rfl

theorem raised (selected : Selected) (heap : Heap) (error : RuntimeError) :
    selected.settle heap (.error error) =
      if (Core.Closure.matchingExceptionClass [selected.expected] error.classify).isSome then .ok .none heap
      else .error (.defined error) heap := rfl

theorem finiteStep (rows : CodeRows) (session : Session) (state : Core.Closure.Finite.Executor.State) :
    let concrete := Active.advance rows.project session (.finite rows state)
    let ordinary := Active.advance rows.project session (.ordinary state.project)
    concrete.1 = ordinary.1 ∧ concrete.2.project = ordinary.2.project := by
  have step := Core.Closure.Finite.Executor.runPrefixWith_project rows session.globals session.classBuilder 1 state
  have labels := congrArg Prod.fst step
  have projected := congrArg Prod.snd step
  exact ⟨labels, projected⟩

theorem faultSeparates {scope : Source.Scope} (session : Session) (selected : Selected)
    (heap : Heap) (stack : Core.Closure.Executor.Stack) (fault : Fault) (rest : List (Instruction scope)) :
    settleCallback session selected (.ordinary (.faulted heap stack fault)) rest =
      .finished (Core.Module.Functions.reachedSession session.globals heap session.lists session.classBuilder)
        (.executorFault fault) := rfl

theorem cutoffSuspends {scope : Source.Scope} (session : Session) (selected : Selected)
    (heap : Heap) (stack : Core.Closure.Executor.Stack) (result : Except RuntimeError Value)
    (rest : List (Instruction scope)) :
    settleCallback session selected (.ordinary (.delivering heap stack result)) rest =
      .selectedCallback session selected (.ordinary (.delivering heap stack result)) rest := rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedCallback
