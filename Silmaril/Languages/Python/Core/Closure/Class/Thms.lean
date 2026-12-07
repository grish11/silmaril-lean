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

end Silmaril.Languages.Python.Core.Closure.Class
