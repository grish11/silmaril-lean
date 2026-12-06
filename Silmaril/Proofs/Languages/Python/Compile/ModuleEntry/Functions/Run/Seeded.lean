module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
public import Silmaril.Languages.Python.Core.Module.SeededCall.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded

open Silmaril.Languages.Python.Core.Module.SeededCall (Failure Namespace Value)
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run
  (Argument Instruction expandStarredList prepareExpandedStarredCall prepareStarredListAssertion
    prepareStarredCall isStarredListNone prepareProtectedStarredDiscard protectedStarredNonList
    protectedStarredNonListWith embed)
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
open Silmaril.Languages.Python
open Silmaril.Languages.Python.Core.Closure (Function)

theorem prepareSeededStarredList_project (space : Namespace) (context : CallContext)
    {callee spread : String} {closure : Function} {object : Core.Closure.FlatList}
    {contents : List Core.Module.TupleDispatch.Element}
    (target : context.heap.lookupGlobal (callbackSession space context.heap).globals callee = some (.function closure))
    (argument : context.heap.lookupGlobal (callbackSession space context.heap).globals spread = some (.flatList object))
    (live : expandStarredList context.heap object = some contents)
    (allowed : context.acceptsStarredList closure contents = true) :
    let session := callbackSession space context.heap
    let prepared := prepareExpandedStarredCall session (.function closure) contents
    prepareStarredListAssertion session callee spread = .ok prepared ∧
      prepareSeededStarredList space context callee spread = .ok prepared := by
  have heap_eq : (callbackSession space context.heap).heap = context.heap := rfl
  constructor
  · simp [prepareStarredListAssertion, prepareStarredCall, heap_eq, target, argument, live]
  · simp [prepareSeededStarredList, readStarredName, target, argument, bind, Except.bind, live, allowed,
      pure, Except.pure]

/-- The Seeded observer consumes the exact return used by Ordinary's
`.returnedNone` stage, not the receipt's rendered value. -/
theorem observeStarredListIn_returned (space : Namespace) (context : CallContext)
    {callee spread : String} {invocation : Core.Module.Functions.Invocation}
    {heap : Core.Closure.Heap} {value : Core.Closure.Value}
    (prepared : prepareSeededStarredList space context callee spread = .ok invocation)
    (returned : (invocation.runPrefix context.table context.fuel).2.state = .finished heap (.ok value)) :
    observeStarredListIn space context callee spread =
      (⟨if isStarredListNone value then .ok none else .error (.raised (.assertionError .empty)),
        [⟨callee, ⟨.ok (seededValue value), none⟩⟩], none⟩, heap) := by
  simp [observeStarredListIn, prepared, returned, settleStarredListIn, reachedArgument,
    observeDirectCall, argumentObservation, Except.bind, Except.map, Except.mapError]

theorem observeStarredListIn_raised (space : Namespace) (context : CallContext)
    {callee spread : String} {invocation : Core.Module.Functions.Invocation}
    {heap : Core.Closure.Heap} {error : Core.Closure.RuntimeError}
    (prepared : prepareSeededStarredList space context callee spread = .ok invocation)
    (raised : (invocation.runPrefix context.table context.fuel).2.state = .finished heap (.error error)) :
    let failure := callbackError (applyGlobalWrites space heap) error
    observeStarredListIn space context callee spread =
      (⟨.error (.ofCall failure), [⟨callee, ⟨.error failure, none⟩⟩], none⟩, heap) := by
  simp [observeStarredListIn, prepared, raised, settleStarredListIn, reachedArgument,
    observeDirectCall, argumentObservation, Except.bind, Except.map, Except.mapError]

theorem protectedStarredFailure_scalar_project (space : Namespace) (context : CallContext)
    {callee : String} {closure : Function}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (target : context.heap.lookupGlobal (callbackSession space context.heap).globals callee = some (.function closure))
    (recorded : closure ∈ context.published)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (eligible : protectedStarredSignature definition = true) (argument : Core.Module.Value) :
    let session := callbackSession space context.heap
    let error := Core.Closure.RuntimeError.starredArgumentNotIterable closure argument
    prepareProtectedStarredDiscard session context.table callee (.inr argument) = .error (.raised error) ∧
      protectedStarredFailure space context callee (.inr argument) = .raised (.runtime error) := by
  have heap_eq : (callbackSession space context.heap).heap = context.heap := rfl
  constructor
  · cases argument <;> simp [prepareProtectedStarredDiscard, prepareStarredCall, heap_eq, target, embed,
      protectedStarredNonList, protectedStarredNonListWith, Core.Closure.Value.scalar?, resolved]
  · cases argument <;> simp [protectedStarredFailure, readStarredName, target, embed, recorded,
      protectedStarredNonListWith, Core.Closure.Value.scalar?, resolved, eligible]

theorem matchHandler_runtimeStock_project (space : Namespace) (heap : Core.Closure.Heap)
    (error : Core.Closure.RuntimeError) (filter : String) (kind : Option Core.Closure.ExceptionClass)
    (visible : space.lookupGlobal filter = kind.map Core.Module.SeededCall.Value.exceptionClass) :
    ((Compile.ModuleEntry.Functions.Run.matchHandler (callbackSession space heap) (.raised error) filter).mapError
      (fun | .raised raised => ModuleFailure.raised (.runtime raised) | _ => .unsupported)) =
        matchHandler space (.raised (.runtime error)) filter := by
  cases kind <;> simp [Compile.ModuleEntry.Functions.Run.matchHandler, matchHandler, callbackSession,
    visible, ordinaryValue?, handlerClass, Core.Closure.Exception.handlerClass,
    Compile.ModuleEntry.Functions.ExceptionalTry.matchClass, Core.Closure.Exception.matchClass,
    Core.Closure.Exception.HandlerClass.checked, Core.Module.SeededCall.Raised.classify, Except.map, Except.mapError]
  rfl

/-- The exact selected descriptor and integer use the same pure binding
failure (or structural fault) on the projected reached heap. -/
theorem protectedKeywordFailure_project (space : Namespace) (context : CallContext)
    {callee : String} (keyword : String) {input : Sum String Int} {closure : Function} {value : Int}
    (target : context.heap.lookupGlobal (callbackSession space context.heap).globals callee = some (.function closure))
    (actual : input.elim (context.heap.lookupGlobal (callbackSession space context.heap).globals)
      (some ∘ Core.Closure.Value.int) = some (.int value))
    (recorded : closure ∈ context.published) :
    protectedKeywordFailure space context callee keyword input =
      keywordPreparationFailure (Compile.ModuleEntry.Functions.Run.prepareProtectedKeywordDiscard
        context.table (callbackSession space context.heap) callee keyword input) := by
  have projectedTarget : (callbackSession space context.heap).heap.lookupGlobal
      (callbackSession space context.heap).globals callee = some (.function closure) := target
  cases input with
  | inl name =>
    change context.heap.lookupGlobal (callbackSession space context.heap).globals name = some (.int value) at actual
    have projectedActual : (callbackSession space context.heap).heap.lookupGlobal
        (callbackSession space context.heap).globals name = some (.int value) := actual
    simp [protectedKeywordFailure, readStarredName, Compile.ModuleEntry.Functions.Run.prepareProtectedKeywordDiscard,
      Compile.ModuleEntry.Functions.Run.prepareKeywordInputs, target, actual, projectedTarget, projectedActual, recorded]
    rfl
  | inr literal =>
    simp [protectedKeywordFailure, readStarredName, Compile.ModuleEntry.Functions.Run.prepareProtectedKeywordDiscard,
      Compile.ModuleEntry.Functions.Run.prepareKeywordInputs, target, projectedTarget, recorded]
    rfl

theorem protectedArityFailure_withinProfile_project (space : Namespace) (context : CallContext)
    {name : String} {arguments : List Core.Module.Functions.Operand} {closure : Function}
    {actuals : List Core.Closure.Value} {heap : Core.Closure.Heap}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (checked : protectedArityOperands arguments = true)
    (prepared : prepareProtectedArityInputs (callbackSession space context.heap) name arguments =
      .ok (.function closure, actuals) heap)
    (recorded : closure ∈ context.published) (integers : actuals.all exactArityActual = true)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (fixed : definition.collectPositionals = false) (noDefaults : definition.savedPositionals = none)
    (profile : 0 < definition.parameters.slots.length ∨ actuals.length = 1)
    (bounded : definition.parameters.slots.length ≤ 3)
    (mismatch : actuals.length ≠ definition.parameters.slots.length)
    (live : Core.Closure.Call.firstDangling closure heap = none) :
    let error := Core.Closure.RuntimeError.positionalArity definition.parameters.slots.length actuals.length
    let ordinary := ((callbackSession space context.heap).prepareCall .discard (.readGlobal name) arguments).runPrefix
      context.table 2
    prepareProtectedArityFailure? space context name arguments = some (.raised (.runtime error), heap) ∧
      (ordinary.1, ordinary.2.state) = ([.complete (.error error)], .finished heap (.error error)) := by
  have binding : Core.Closure.Dispatch.bindDefinition closure definition actuals heap =
      .error (.defined (.positionalArity definition.parameters.slots.length actuals.length)) := by
    simp [Core.Closure.Dispatch.bindDefinition, Core.Closure.Dispatch.prepareInputs, Core.Closure.Call.bindPositional,
      live, fixed, noDefaults, mismatch]
  constructor
  · simp [prepareProtectedArityFailure?, checked, prepared, recorded, integers, protectedArityFailure,
      resolved, protectedStarredSignature, fixed, noDefaults, profile, bounded, mismatch, binding]
  · have evaluated : Core.Closure.Executor.evalCallIn (callbackSession space context.heap).globals
        (callbackSession space context.heap).heap (⟨fun _ => none, Fin.elim0, Fin.elim0⟩ : Core.Closure.Frame ⟨1, 0, 0⟩)
        (Core.Module.Functions.Operand.readGlobal name).lower (arguments.map (·.lower)) =
          .ok (.function closure, actuals) heap := prepared
    simp [Core.Module.Functions.Session.prepareCall, Core.Module.Functions.Invocation.runPrefix,
      Core.Closure.Executor.runPrefixWith, Core.Closure.Executor.advanceWith, Core.Closure.Executor.invoke,
      evaluated, Core.Closure.Value.nativeCallable?, Core.Closure.Dispatch.dispatch,
      resolved, binding, Core.Closure.Executor.failDispatch, Core.Closure.Executor.fail, Core.Closure.Call.finish]

theorem protectedNullaryArityFailure_project (space : Namespace) (context : CallContext)
    {name : String} {arguments : List Core.Module.Functions.Operand} {closure : Function}
    {argument : Int} {heap : Core.Closure.Heap}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (checked : protectedArityOperands arguments = true)
    (prepared : prepareProtectedArityInputs (callbackSession space context.heap) name arguments =
      .ok (.function closure, [.int argument]) heap)
    (recorded : closure ∈ context.published)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (fixed : definition.collectPositionals = false) (noDefaults : definition.savedPositionals = none)
    (nullary : definition.parameters.slots.length = 0)
    (live : Core.Closure.Call.firstDangling closure heap = none) :
    let error := Core.Closure.RuntimeError.positionalArity 0 1
    let ordinary := ((callbackSession space context.heap).prepareCall .discard (.readGlobal name) arguments).runPrefix
      context.table 2
    prepareProtectedArityFailure? space context name arguments = some (.raised (.runtime error), heap) ∧
      (ordinary.1, ordinary.2.state) = ([.complete (.error error)], .finished heap (.error error)) := by
  simpa [nullary] using protectedArityFailure_withinProfile_project space context checked prepared recorded
    (by simp [exactArityActual]) resolved fixed noDefaults (Or.inr rfl) (by simp [nullary]) (by simp [nullary]) live

theorem observeNestedCallIn_instance {space : Namespace} {context : CallContext}
    {outer inner className : String} {operand : Core.Module.Functions.Operand}
    {value : Value} {kind : Core.Module.SeededCall.Builtin} {result : Bool}
    (helper : space.lookupGlobal outer = some (.helper .assertTrue))
    (probe : space.lookupGlobal inner = some (.builtin .isinstance))
    (evaluated : (lowerCallOperand operand).eval space #v[] = .ok value)
    (classBinding : space.lookupGlobal className = some (.builtin kind))
    (tested : Core.Module.SeededCall.invoke (.builtin .isinstance) [value, .builtin kind] =
      .ok (.bool result)) :
    observeNestedCallIn space context .discard outer
      [.call inner [operand, .readGlobal className]] =
      (⟨if result then .ok none else .error (.raised (.assertionError (.boolean false))),
        [⟨inner, ⟨.ok (.bool result), none⟩⟩,
         ⟨outer, ⟨if result then .ok .none else .error (.raised (.assertionError (.boolean false))), none⟩⟩], none⟩,
        context.heap) := by
  have resolved : Core.Module.SeededCall.resolveCall space #v[] (.global inner)
      [lowerCallOperand operand, lowerCallOperand (.readGlobal className)] =
      .ok (.builtin .isinstance, [value, .builtin kind]) := by
    have readClass : (lowerCallOperand (.readGlobal className)).eval space #v[] =
        .ok (.builtin kind) := by
      simp [lowerCallOperand, Core.Module.SeededCall.Operand.eval, classBinding]
    have readProbe : (Core.Module.SeededCall.Operand.global inner).eval space #v[] =
        .ok (.builtin .isinstance) := by
      simp [Core.Module.SeededCall.Operand.eval, probe]
    simp only [Core.Module.SeededCall.resolveCall, Core.Module.SeededCall.Operand.evalList,
      evaluated, readClass, readProbe, Except.bind, Except.map]
  have testedObservation : Core.Module.SeededCall.invokeObserved (.builtin .isinstance)
      [value, .builtin kind] = ⟨.ok (.bool result), none⟩ := by
    cases value <;> cases kind <;>
      exact congrArg (fun outcome => Core.Module.SeededCall.CallObservation.mk outcome none) tested
  have assertionObservation : Core.Module.SeededCall.invokeObserved (.helper .assertTrue) [.bool result] =
      ⟨if result then .ok .none else .error (.raised (.assertionError (.boolean false))), none⟩ := by
    change Core.Module.SeededCall.CallObservation.mk
      (Core.Module.SeededCall.invoke (.helper .assertTrue) [.bool result]) none = _
    cases result <;> simp [Core.Module.SeededCall.invoke_assertTrue_true,
      Core.Module.SeededCall.invoke_assertTrue_false]
  cases result <;>
    simp [observeNestedCallIn, observeRemainingCallIn, observeArgumentsIn, observeArgumentIn, observeNamedArgument,
      argumentObservation,
      resolved, helper, invokeArgumentIn, invokeNestedTarget, invokeDescriptor, acceptObservation,
      acceptCall, testedObservation, assertionObservation, Except.bind, Except.map, Except.mapError,
      ModuleFailure.ofCall]

theorem observeNestedCallIn_intInstance {space : Namespace} {context : CallContext}
    {outer inner className : String} (value : Int)
    (helper : space.lookupGlobal outer = some (.helper .assertTrue))
    (probe : space.lookupGlobal inner = some (.builtin .isinstance))
    (classBinding : space.lookupGlobal className = some (.builtin .int)) :
    observeNestedCallIn space context .discard outer
      [.call inner [.literal (.int value), .readGlobal className]] =
      (⟨.ok none, [⟨inner, ⟨.ok (.bool true), none⟩⟩, ⟨outer, ⟨.ok .none, none⟩⟩], none⟩, context.heap) :=
  observeNestedCallIn_instance helper probe rfl classBinding
    (Core.Module.SeededCall.invoke_isinstance_int_int value)

theorem observeNestedCallIn_innerPreparationError {space : Namespace} {context : CallContext}
    {outer inner : String} {operands : List Core.Module.Functions.Operand} {callee : Value} {error : Failure}
    (outerFound : space.lookupGlobal outer = some callee)
    (failed : Core.Module.SeededCall.resolveCall space #v[] (.global inner) (operands.map lowerCallOperand) =
      .error error) :
    observeNestedCallIn space context .discard outer [.call inner operands] =
      (⟨.error (.ofCall error), [⟨inner, ⟨.error error, none⟩⟩], none⟩, context.heap) := by
  simp [observeNestedCallIn, observeRemainingCallIn, observeArgumentsIn, observeArgumentIn, observeNamedArgument,
    argumentObservation,
    outerFound, failed, Except.mapError]

theorem evalDictionaryGet_agrees (space : Namespace) (heap : Core.Closure.Heap)
    (globals : Core.Closure.Executor.GlobalLookup) (test : Core.Module.Dictionary.Get)
    (same : (fun name => (space.lookupGlobal name).map Value.dictionaryRead) =
      fun name => (globals name).map Core.Closure.Value.dictionaryRead) :
    evalDictionaryGet space heap test =
      ((Core.Closure.evalDictionaryGet heap globals test).map seededValue).mapError (fun
        | .defined error => .raised (.runtime error)
        | _ => .unsupported) := by
  unfold evalDictionaryGet Core.Closure.evalDictionaryGet
  rw [same]
  cases test.eval (fun name => (globals name).map Core.Closure.Value.dictionaryRead) heap.dictionaryEntries? with
  | error error => cases error <;> rfl
  | ok value =>
    cases value with
    | text _ => rfl
    | scalar value => cases value <;> rfl

theorem intDivMod_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (op : Core.Closure.IntDivModOp) (numerator divisor : Int) :
    (lowerCallOperand (.intDivMod op numerator divisor)).eval space #v[] =
      (((Core.Module.Functions.Operand.intDivMod op numerator divisor).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith]
  cases op.eval numerator divisor <;> rfl

theorem intTrueDiv_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (numerator divisor : Int) :
    (lowerCallOperand (.intTrueDiv numerator divisor)).eval space #v[] =
      (((Core.Module.Functions.Operand.intTrueDiv numerator divisor).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith]
  cases Core.Closure.trueDivideInt numerator divisor <;> rfl

theorem floatDivMod_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (op : Core.Binary64.FloatDivModOp) (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatDivMod op operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatDivMod op operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith, Core.Module.SeededCall.floatDivisionResult]
  cases Core.Closure.floatDivMod op operands <;> rfl

theorem floatDiv_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatDiv operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatDiv operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith]
  cases Core.Closure.trueDivideFloat operands <;> rfl

private theorem floatArithmeticResult_agrees
    (result : Except Core.Binary64.FloatArithmeticError Silmaril.Numeric.Ieee754.F64.Finite) :
    Core.Module.SeededCall.floatArithmeticResult result =
      ((Core.Closure.floatArithmeticResult result).map seededValue).mapError (fun
        | .defined error => .raised (.runtime error)
        | _ => .unsupported) := by
  cases result with
  | ok _ => rfl
  | error error => cases error <;> rfl

private theorem reachedValue (heap : Core.Closure.Heap) (result : Except Core.Closure.Failure Core.Closure.Value) :
    Core.Closure.Executor.preparationResult (Core.Closure.Executor.withHeap heap result) = result := by
  cases result <;> rfl

theorem mixedAdd_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (integer : Int) (floating : Silmaril.Numeric.Ieee754.F64.Finite) :
    (lowerCallOperand (.mixedAdd integer floating)).eval space #v[] =
      (((Core.Module.Functions.Operand.mixedAdd integer floating).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [Core.Module.Functions.Operand.lower, Core.Closure.Executor.Operand.evalIn,
    Core.Closure.Executor.Operand.prepareIn, Core.Closure.Executor.Operand.evalWith, reachedValue, lowerCallOperand,
    Core.Module.SeededCall.Operand.eval, Core.Closure.mixedAdd]
  exact floatArithmeticResult_agrees (Core.Binary64.mixedAdd integer floating)

theorem floatAdd_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (left right : Silmaril.Numeric.Ieee754.F64.Finite) :
    (lowerCallOperand (.floatAdd left right)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatAdd left right).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith, Core.Closure.floatAdd]
  cases Core.Binary64.addFinite? left right <;> rfl

theorem floatSub_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatSub operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatSub operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [Core.Module.Functions.Operand.lower, Core.Closure.Executor.Operand.evalIn,
    Core.Closure.Executor.Operand.prepareIn, Core.Closure.Executor.Operand.evalWith, reachedValue, lowerCallOperand,
    Core.Module.SeededCall.Operand.eval, Core.Closure.floatSub]
  exact floatArithmeticResult_agrees (Core.Binary64.subtract operands)

theorem floatMul_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatMul operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatMul operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [Core.Module.Functions.Operand.lower, Core.Closure.Executor.Operand.evalIn,
    Core.Closure.Executor.Operand.prepareIn, Core.Closure.Executor.Operand.evalWith, reachedValue, lowerCallOperand,
    Core.Module.SeededCall.Operand.eval, Core.Closure.floatMul]
  exact floatArithmeticResult_agrees (Core.Binary64.multiply operands)

theorem observeArguments_iff {space : Namespace} {arguments : List Argument}
    {values : Except Failure (List Value)} {calls : List CallEvent} :
    observeArguments space arguments = (values, calls) ↔ EvaluatesArguments space arguments values calls := by
  constructor
  · induction arguments generalizing values calls with
    | nil =>
      intro observed
      cases observed
      exact .nil
    | cons argument rest ih =>
      intro observed
      cases first : observeArgument space argument with
      | mk result firstCalls =>
        cases result with
        | error error =>
          rw [observeArguments, first] at observed
          cases observed
          exact .stop first
        | ok value =>
          cases tail : observeArguments space rest with
          | mk tailValues tailCalls =>
            rw [observeArguments, first, tail] at observed
            cases observed
            exact .next first (ih tail)
  · intro evaluated
    induction evaluated with
    | nil => rfl
    | stop failed => simp [observeArguments, failed]
    | next first _ ih => simp [observeArguments, first, ih]

theorem preserves_builtins {scope : Languages.Python.Source.Scope} (space : Namespace)
    (instructions : List (Instruction scope)) (context : CallContext) (lists : Core.Module.ListHeap) :
    (runInstructionsIn space context instructions lists).residual.builtins = space.builtins := by
  induction instructions generalizing space context lists with
  | nil => rfl
  | cons instruction rest ih =>
    cases instruction <;> simp only [runInstructionsIn]
    case tryCalls plan =>
      split <;> simp [ih, TryReached.namespaceIn]
    all_goals
      split
      · simp [Effect.reachedNamespace]
        split <;> rfl
      · rw [ih]
        rename_i binding _
        cases binding with
        | none =>
          simp [Effect.reachedNamespace]
          split <;> rfl
        | some pair =>
          obtain ⟨name, value⟩ := pair
          simp [Effect.reachedNamespace, Namespace.bind_preserves_builtins]
          split <;> rfl

theorem run_directDiscard {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {rest : List (Instruction scope)}
    (found : space.lookupGlobal name = some (.function closure))
    (admitted : context.acceptsPublishedCall closure = true) :
    runInstructionsIn space context (.call .discard name [] :: rest) =
      let invocation := callbackInvocation space context.heap closure
      match (invocation.runPrefix context.table context.fuel).2.state with
      | .finished heap (.ok value) =>
        let tail := runInstructionsIn (applyGlobalWrites space heap) { context with heap := heap.clearGlobalWrites } rest
        { tail with calls := ⟨name, ⟨.ok (seededValue value), none⟩⟩ :: tail.calls }
      | .finished heap (.error error) =>
        let failure := callbackError (applyGlobalWrites space heap) error
        ⟨applyGlobalWrites space heap, .error (.ofCall failure), [⟨name, ⟨.error failure, none⟩⟩], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .faulted heap _ fault => ⟨applyGlobalWrites space heap, .error (.directCallFault fault), [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .running heap .. | .delivering heap .. | .receiving heap .. =>
        ⟨applyGlobalWrites space heap, .error .directCallFuelExhausted, [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ := by
  have recorded : closure ∈ context.published := by
    by_contra absent
    simp [CallContext.acceptsPublishedCall, CallContext.acceptsCallFrom, absent] at admitted
  simp [runInstructionsIn, effectWithLists, effect, observeFlatCallIn, Core.Module.SeededCall.resolveCall,
    Core.Module.SeededCall.Operand.eval, found, Core.Module.SeededCall.Operand.evalList,
    Except.bind, Except.map, invokeSavedDiscard?, recorded, invokeFlatCall, admitted]
  generalize (callbackInvocation space context.heap closure |>.runPrefix context.table context.fuel).2.state =
    state
  cases state with
  | finished heap result => cases result <;> rfl
  | _ => rfl

theorem run_directDiscard_unsupported {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {rest : List (Instruction scope)}
    (found : space.lookupGlobal name = some (.function closure))
    (rejected : context.acceptsPublishedCall closure = false)
    (notSaved : closure ∉ context.savedPublished) :
    runInstructionsIn space context (.call .discard name [] :: rest) =
      ⟨applyGlobalWrites space context.heap, .error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], context.heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ := by
  simp [runInstructionsIn, effectWithLists, effect, finishGlobalWrites, applyGlobalWrites, observeFlatCallIn, Core.Module.SeededCall.resolveCall,
    Core.Module.SeededCall.Operand.eval, found, Core.Module.SeededCall.Operand.evalList,
    Except.bind, Except.map, Except.mapError, invokeSavedDiscard?, notSaved, invokeFlatCall, rejected,
    acceptObservation, ModuleFailure.ofCall]

theorem effect_savedDiscard {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {arguments : List Core.Module.Functions.Operand}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (integers : List Int) (bounded : integers.length ≤ 9)
    (selected : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, integers.map .int))
    (recorded : closure ∈ context.savedPublished) (notFixed : closure ∉ context.published)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (checked : savedDiscardProfile definition = true) :
    effect (scope := scope) space context (.call .discard name arguments) .empty =
      finishGlobalWrites space (
        let actuals := integers.map fun value => Core.Module.Functions.Operand.literal (.int value)
        match observeDirectCall space (ordinaryCall space context closure actuals) with
        | (.ok result, heap) => (acceptObservation .discard name result heap, heap)
        | (.error error, heap) => (⟨.error error, [], none⟩, heap)) := by
  have mapped (xs : List Int) : (xs.map Value.int).mapM factoryOperand =
      some (xs.map fun value => Core.Module.Functions.Operand.literal (.int value)) := by
    induction xs with
    | nil => rfl
    | cons n rest ih =>
      simp only [List.map_cons, List.mapM_cons, factoryOperand, ih]
      rfl
  simp [effect, observeFlatCallIn, selected, invokeSavedDiscard?, recorded, notFixed, resolved,
    checked, bounded, mapped]
  obtain ⟨result, heap⟩ := observeDirectCall space
    (ordinaryCall space context closure (integers.map fun value => .literal (.int value)))
  cases result <;> rfl

theorem factoryOperands_iff {values : List Value} {operands : List Core.Module.Functions.Operand} :
    factoryOperands values = some operands ↔
      ∃ integers : List Int, integers.length ≤ 3 ∧ values = integers.map .int ∧
        operands = integers.map (fun value => .literal (.int value)) := by
  have mapped (values : List Value) (operands : List Core.Module.Functions.Operand) :
      values.mapM factoryOperand = some operands ↔
        ∃ integers : List Int, values = integers.map .int ∧
          operands = integers.map (fun value => .literal (.int value)) := by
    induction values generalizing operands with
    | nil =>
      constructor
      · intro equal
        exact ⟨[], rfl, by simpa using equal.symm⟩
      · rintro ⟨integers, empty, rfl⟩
        cases integers <;> simp_all
    | cons value values ih =>
      constructor
      · intro equal
        cases value with
        | int value =>
          cases tail : values.mapM factoryOperand with
          | none => simp [factoryOperand, tail] at equal
          | some tailOperands =>
            obtain ⟨integers, source, target⟩ := (ih tailOperands).mp tail
            exact ⟨value :: integers, by simp [source], by
              simpa [factoryOperand, tail, target] using equal.symm⟩
        | _ => simp [factoryOperand] at equal
      · rintro ⟨integers, source, rfl⟩
        cases integers with
        | nil => simp at source
        | cons first rest =>
          simp only [List.map_cons, List.cons.injEq] at source
          obtain ⟨rfl, remaining⟩ := source
          have tail := (ih _).mpr ⟨rest, remaining, rfl⟩
          simp [factoryOperand, tail]
  constructor
  · intro accepted
    by_cases length : values.length ≤ 3
    · simp only [factoryOperands, length, ite_true, mapped] at accepted
      obtain ⟨integers, source, target⟩ := accepted
      exact ⟨integers, by simpa [source] using length, source, target⟩
    · simp [factoryOperands, length] at accepted
  · rintro ⟨integers, length, rfl, rfl⟩
    have size : (integers.map Value.int).length ≤ 3 := by simpa using length
    simp only [factoryOperands, size, ite_true, mapped]
    exact ⟨integers, rfl, rfl⟩

theorem run_factory_unrecorded {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name target : String} {closure : Function} {arguments : List Core.Module.Functions.Operand}
    {values : List Value} {rest : List (Instruction scope)}
    (resolved : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, values))
    (unpublished : closure ∉ context.published) (unescaped : closure ∉ context.escaped) :
    runInstructionsIn space context (.call (.bindGlobal target) name arguments :: rest) =
      ⟨applyGlobalWrites space context.heap, .error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], context.heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ := by
  have denied (arity : Nat) : context.acceptsFactory closure arity = false := by
    simp [CallContext.acceptsFactory, CallContext.acceptsCallFrom, unpublished, unescaped]
  have deniedTuple (arity : Nat) : context.acceptsTupleResult closure arity = false := by
    simp [CallContext.acceptsTupleResult, CallContext.acceptsPublishedCall, CallContext.acceptsCallFrom, unpublished]
  have deniedClass : context.classFactoryOrigin closure = .other := by
    simp [CallContext.classFactoryOrigin, unpublished]
  cases operands : factoryOperands values <;>
    simp [runInstructionsIn, effectWithLists, effect, finishGlobalWrites, applyGlobalWrites, observeFlatCallIn, resolved, invokeSavedDiscard?, invokeFlatCall, operands, denied, deniedTuple, deniedClass,
      invokePublishedFloat, unpublished, acceptObservation, ModuleFailure.ofCall, Except.bind, Except.mapError]

theorem run_factory {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name target : String} {closure : Function} {arguments operands : List Core.Module.Functions.Operand}
    {values : List Value} {rest : List (Instruction scope)}
    (resolved : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, values))
    (profile : factoryOperands values = some operands)
    (admitted : context.acceptsFactory closure operands.length = true) :
    runInstructionsIn space context (.call (.bindGlobal target) name arguments :: rest) =
      match ordinaryCall space context closure operands with
      | .finished heap (.ok (.function result)) =>
        let tail := runInstructionsIn ((applyGlobalWrites space heap).bindGlobal target (.function result))
          { context with heap := heap.clearGlobalWrites, escaped := result :: context.escaped } rest
        { tail with calls := ⟨name, ⟨.ok (.function result), none⟩⟩ :: tail.calls }
      | .finished heap (.ok _) =>
        ⟨applyGlobalWrites space heap, .error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .finished heap (.error error) =>
        let failure := callbackError (applyGlobalWrites space heap) error
        ⟨applyGlobalWrites space heap, .error (.ofCall failure), [⟨name, ⟨.error failure, none⟩⟩], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .faulted heap _ fault => ⟨applyGlobalWrites space heap, .error (.directCallFault fault), [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .running heap .. | .delivering heap .. | .receiving heap .. =>
        ⟨applyGlobalWrites space heap, .error .directCallFuelExhausted, [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ := by
  simp only [runInstructionsIn, effectWithLists, effect, observeFlatCallIn, resolved, invokeSavedDiscard?, invokeFlatCall, profile, admitted, ite_true]
  generalize ordinaryCall space context closure operands = state
  cases state with
  | finished heap result =>
    cases result with
    | ok value => cases value <;> rfl
    | error error => rfl
  | _ => rfl

theorem run_class_factory {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name target : String} {closure : Function} {arguments operands : List Core.Module.Functions.Operand}
    {values : List Value} {rest : List (Instruction scope)} {heap : Core.Closure.Heap}
    {definition : Core.Closure.LinkedClass}
    (resolved : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, values))
    (profile : factoryOperands values = some operands)
    (noClosure : context.acceptsFactory closure operands.length = false)
    (noTuple : context.acceptsTupleResult closure operands.length = false)
    (origin : context.classFactoryOrigin closure = .classValue)
    (finished : ordinaryCall space context closure operands = .finished heap (.ok (.linkedClass definition)))
    (live : (Core.Closure.Class.checkedLineage heap definition).isOk = true) :
    runInstructionsIn space context (.call (.bindGlobal target) name arguments :: rest) =
      let tail := runInstructionsIn ((applyGlobalWrites space heap).bindGlobal target (.linkedClass definition))
        { context with heap := heap.clearGlobalWrites } rest
      { tail with calls := ⟨name, ⟨.ok (.linkedClass definition), none⟩⟩ :: tail.calls } := by
  simp only [runInstructionsIn, effectWithLists, effect, observeFlatCallIn, resolved, invokeSavedDiscard?, invokeFlatCall, profile, noClosure,
    noTuple, Bool.false_eq_true, ite_false, origin, finished, observeClassFactory, live, ite_true]
  rfl

theorem run_adjacentKeywordDiscard {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {value : Int} {rest : List (Instruction scope)}
    (found : space.lookupGlobal name = some (.function closure))
    (admitted : context.acceptsPublishedCall closure 1 = true) :
    runInstructionsIn space context (.adjacentKeywordDiscard name value :: rest) =
      let invocation := (callbackSession space context.heap).prepareCall .discard
        (.literal (.function closure)) [.literal (.int value)]
      match (invocation.runPrefix context.table context.fuel).2.state with
      | .finished heap (.ok result) =>
        let tail := runInstructionsIn (applyGlobalWrites space heap) { context with heap := heap.clearGlobalWrites } rest
        { tail with calls := ⟨name, ⟨.ok (seededValue result), none⟩⟩ :: tail.calls }
      | .finished heap (.error error) =>
        let failure := callbackError (applyGlobalWrites space heap) error
        ⟨applyGlobalWrites space heap, .error (.ofCall failure), [⟨name, ⟨.error failure, none⟩⟩], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .faulted heap _ fault => ⟨applyGlobalWrites space heap, .error (.directCallFault fault), [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .running heap .. | .delivering heap .. | .receiving heap .. =>
        ⟨applyGlobalWrites space heap, .error .directCallFuelExhausted, [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ :=
  by
    simp [runInstructionsIn, effectWithLists, effect, invokeAdjacentKeywordDiscard, found, admitted]
    generalize (((callbackSession space context.heap).prepareCall .discard
      (.literal (.function closure)) [.literal (.int value)]).runPrefix context.table context.fuel).2.state =
      state
    cases state with
    | finished heap result => cases result <;> rfl
    | _ => rfl

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
