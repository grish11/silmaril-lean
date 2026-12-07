module

public import Silmaril.Languages.Python.Core.Closure.ClassMethod.Defs

public section
namespace Silmaril.Languages.Python.Core.Closure.ClassMethod

theorem construct_function (heap : Heap) (fn : Function) :
    construct [.function fn] heap =
      .ok (.classMethod ⟨⟨heap.next⟩, fn⟩) (heap.allocate (.classMethod ⟨⟨heap.next⟩, fn⟩)).2 := rfl

theorem constructed_wrapped (heap : Heap) (fn : Function) :
    let wrapper : ClassMethod := ⟨⟨heap.next⟩, fn⟩
    wrapped? (heap.allocate (.classMethod wrapper)).2 wrapper = some fn := by
  simp [wrapped?, Heap.allocate, Heap.reserve, Heap.lookup]

theorem construct_scalar (heap : Heap) (value : Core.Module.Value) :
    construct [Value.ofScalar value] heap = .error .unsupportedPreparedCall heap := by
  cases value <;> rfl

end Silmaril.Languages.Python.Core.Closure.ClassMethod
