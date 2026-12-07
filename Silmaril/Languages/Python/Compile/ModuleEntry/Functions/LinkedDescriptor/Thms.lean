module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor.Defs

public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor

open Core.Closure (Value Heap LinkedClass LinkedInstance Function Failure)
open DecoratedDefinition (Reached Stop)

/-- A published setter is not a non-data slot, even if it has no getter.
`select` must classify before it can prefer an instance field. -/
theorem classify_setter {heap : Heap} {descriptor receiver : LinkedInstance}
    {owner definition : LinkedClass} {setter : Function}
    {dictionary : Option Core.Module.Dictionary.Object} {entries : List Core.Module.Dictionary.Entry}
    (parts : Core.Closure.Class.instanceParts heap descriptor = .ok (definition, dictionary, entries))
    (method : definition.method = some ("__set__", setter)) :
    classify heap receiver owner (.instanceRef descriptor) = .error .unsupportedClass := by
  simp only [classify, parts, bind, Except.bind]
  split <;> simp_all [Core.Closure.Class.reserved] <;> rfl

theorem preferOwn_some (entry : Core.Module.TupleDispatch.Element) (selected : Selection) :
    preferOwn (some entry) selected = .value (Value.ofTupleElement entry) := rfl

theorem storeAfterRhs_fault (target : EStateM Stop Reached Value)
    (store : Value → Value → EStateM Stop Reached Unit) (fault : Stop) (initial reached : Reached) :
    storeAfterRhs (fun _ => .error fault reached) target store initial = .error fault reached := rfl

theorem storeAfterRhs_saved (store : Value → Value → EStateM Stop Reached Unit)
    (saved receiver : Value) (initial afterRhs afterTarget : Reached) :
    storeAfterRhs (fun _ => .ok saved afterRhs) (fun _ => .ok receiver afterTarget) store initial =
      store receiver saved afterTarget := rfl

theorem assertAfterGet_fault (read : Value → EStateM Stop Reached Value)
    (test : Value → EStateM Stop Reached Unit) (fault : Stop) (initial reached : Reached) :
    assertAfterGet (fun _ => .error fault reached) read test initial = .error fault reached := rfl

theorem assertAfterGet_return (read : Value → EStateM Stop Reached Value)
    (test : Value → EStateM Stop Reached Unit) (actual : Value) (initial reached : Reached) :
    assertAfterGet (fun _ => .ok actual reached) read test initial =
      (match read actual reached with
      | .ok field next => test field next
      | .error fault next => .error fault next) := by
  cases reachedRead : read actual reached <;> simp [assertAfterGet, bind, EStateM.bind, reachedRead]

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LinkedDescriptor
