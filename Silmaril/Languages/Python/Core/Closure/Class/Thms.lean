module

public import Silmaril.Languages.Python.Core.Closure.Class.Defs

@[expose] public section

namespace Silmaril.Languages.Python.Core.Closure.Class

theorem exactClassValueIs_of_keys {heap : Heap} {left right : Value} {first second : ExactClassKey}
    (lhs : exactClassKey? heap left = some first) (rhs : exactClassKey? heap right = some second) :
    exactClassValueIs heap left right = .ok (.bool (first == second)) := by
  simp [exactClassValueIs, lhs, rhs, Pure.pure, Except.pure]

theorem exactIdentityIs_of_keys {heap : Heap} {left right : Value} {first second : ExactIdentityKey}
    (lhs : exactIdentityKey? heap left = some first) (rhs : exactIdentityKey? heap right = some second) :
    exactIdentityIs heap left right = .ok (.bool (first == second)) := by
  simp [exactIdentityIs, lhs, rhs, Pure.pure, Except.pure]

theorem exactClassValueIs_int_instance (heap : Heap) (n : Int) :
    exactClassValueIs heap (.int n) (.stockBuiltin .int) = .error .unsupportedStockClassReceiver := rfl

/-- A possibly descriptor-valued slot is excluded before an ordinary
instance dictionary write, even when the instance already has that key. -/
theorem storeAttribute_suiteBlocked {heap : Heap} {instanceValue : LinkedInstance}
    {definition : LinkedClass} {dictionary : Option Core.Module.Dictionary.Object}
    {entries : List Core.Module.Dictionary.Entry} {field : String} {source : Value}
    (plainName : reserved field = false)
    (parts : instanceParts heap instanceValue = .ok (definition, dictionary, entries))
    (blocked : definition.blocksSuiteField (Core.Text.ofString field) = true) :
    storeAttribute heap (.linkedInstance instanceValue) field source = .error .unsupportedClass := by
  simp only [storeAttribute, plainName, Bool.false_eq_true, ite_false, parts, blocked, ite_true,
    bind, Except.bind]
  rfl

end Silmaril.Languages.Python.Core.Closure.Class
