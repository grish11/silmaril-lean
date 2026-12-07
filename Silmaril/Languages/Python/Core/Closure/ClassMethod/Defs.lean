module

public import Silmaril.Languages.Python.Core.Closure.Defs

/-! # Exact classmethod wrapping of an already evaluated linked function -/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.ClassMethod

/-- This is the constructor's positional profile, not `__get__` or a
Python frame entry. Other one-argument payloads are outside the model;
CPython can wrap even a non-callable and fail later. -/
def construct (arguments : List Value) : EStateM Failure Heap Value := fun heap =>
  match arguments with
  | [.function fn] =>
    let wrapper : ClassMethod := ⟨⟨heap.next⟩, fn⟩
    .ok (.classMethod wrapper) (heap.allocate (.classMethod wrapper)).2
  | [_] => .error .unsupportedPreparedCall heap
  | _ => .error (.defined (.raisedInstance (.message .typeError
      (Core.Text.ofString s!"classmethod expected 1 argument, got {arguments.length}")))) heap

/-- Read the live witness, not the claimed function of an arbitrary handle.
This is a model projection, not an implementation of attribute lookup. -/
def wrapped? (heap : Heap) (wrapper : ClassMethod) : Option Function :=
  match heap.lookup wrapper.identity with
  | some (some (.classMethod stored)) => if stored = wrapper then some stored.function else none
  | _ => none

end Silmaril.Languages.Python.Core.Closure.ClassMethod
