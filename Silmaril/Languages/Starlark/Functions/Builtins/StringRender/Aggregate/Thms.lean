module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringRender.Aggregate

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

theorem aggregateRuns_iff (heap : Heap) (kind : StringRender) (fuel : Nat) (tasks : List RenderTask)
    (reversed : List FormatPiece) (out : Except Error (List FormatPiece)) :
    AggregateRuns heap kind fuel tasks reversed out ↔ scanAggregate heap kind fuel tasks reversed = out :=
  Proofs.Languages.Starlark.Functions.Builtins.aggregateRuns_iff heap kind fuel tasks reversed out

theorem heapStringRenders_iff (heap : Heap) (kind : StringRender) (value : Lists.Value) (out : Except Error Lists.Value) :
    HeapStringRenders heap kind value out ↔ stringRenderIn heap kind value = out :=
  Proofs.Languages.Starlark.Functions.Builtins.heapStringRenders_iff heap kind value out

/-- Aggregate rendering reads, but does not modify, the reached argument state. -/
theorem stringRenderInAt_eq_of_renders {kind : StringRender} {value : Lists.Value} {out : Except Error Lists.Value}
    (state : State) (ran : HeapStringRenders state.heap kind value out) :
    stringRenderInAt kind value state = fromExcept out state := by
  rw [stringRenderInAt, (heapStringRenders_iff ..).mp ran]

end Silmaril.Languages.Starlark.Functions.Builtins
