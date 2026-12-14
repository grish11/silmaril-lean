module

public import Silmaril.Proofs.Wasm.Execution.ForthLinked.External
import Silmaril.Wasm.Execution.ForthVM.Thms

/-! Induction over the open machine, using the closed interpreter's dispatch theorem. -/

public section
namespace Silmaril.Proofs.Wasm.Execution.ForthLinked

open Silmaril.Wasm Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.Execution.ForthLinked Silmaril.Wasm.Numerics Silmaril.Wasm.Validation
open ForthVM (Cell Stack args)

variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {s t : Store H} {a b : Nat} {r : Result} {c x : Cell} {st : Stack}

private theorem arity (run : Runs P host a s c st t r) : ∀ vs, r = .values vs → vs.length = 1 := by
  induction run with
  | answer | empty => simp
  | next _ _ ih | word _ _ _ ih => exact ih
  | abrupt _ _ hr => rcases hr with rfl | ⟨_, rfl⟩ <;> simp

private theorem entry_expand : Expand entryType (Ty.funcOf [.i32, .i32] [.i64]) :=
  Expand.iff.mpr rfl

private theorem worker_expand : Expand workerType (Ty.funcOf [.i32, .i32, .i32, .i32] [.i64]) :=
  Expand.iff.mpr rfl

theorem invoke_ok (hi : Installed s a b) (code input : Cell) :
    InvokeOk s b [.i32 code, .i32 input] :=
  ⟨_, _, _, hi.entryAt, entry_expand, .cons (.num _) (.cons (.num _) .nil)⟩

private theorem from_leaf (hi : Installed s a b) (len : ∀ vs, r = .values vs → vs.length = 1)
    (leaf : Steps P host
      ⟨s, frame a b c st, ForthVM.resume ⟨2⟩ external c (ForthVM.action c st)⟩
      ⟨t, frame a b c st, r.toAdmin⟩) :
    Steps P host (invoke s (b + 1) (args c st)) ⟨t, {}, r.toAdmin⟩ :=
  invoke_body hi.workerAt worker_expand rfl len (ForthVM.dispatch_steps rfl leaf)

private theorem worker_steps (keep : KeepsFunctions host)
    (run : Runs P host a s c st t r) (hi : Installed s a b) :
    Steps P host (invoke s (b + 1) (args c st)) ⟨t, {}, r.toAdmin⟩ := by
  have len := arity run
  induction run with
  | answer h =>
    apply from_leaf hi len
    rw [h]
    exact .refl
  | next h _ ih =>
    apply from_leaf hi len
    rw [h]
    exact call_steps (idx := ⟨2⟩) rfl hi.workerAt (ih hi len)
  | empty h =>
    apply from_leaf hi len
    rw [h]
    exact empty_steps
  | word h call _ ih =>
    have hi' := installed_of_prefix hi (steps_prefix keep call)
    apply from_leaf hi len
    rw [h]
    exact word_steps hi call (call_steps (idx := ⟨2⟩) rfl hi'.workerAt (ih hi' len))
  | abrupt h call hr =>
    apply from_leaf hi len
    rw [h]
    exact abrupt_steps hi hr call

theorem invoke_steps (keep : KeepsFunctions host) (hi : Installed s a b)
    (run : Runs P host a s c (.one x) t r) :
    Steps P host (invoke s b [.i32 c, .i32 x]) ⟨t, {}, r.toAdmin⟩ := by
  let f := Frame.forCall (modInst a b) [.i32 c, .i32 x] []
  have call := call_steps (f := f) (idx := ⟨2⟩) rfl hi.workerAt (worker_steps keep run hi)
  exact invoke_body hi.entryAt entry_expand rfl (arity run) (ForthVM.entry_steps rfl call)

end Silmaril.Proofs.Wasm.Execution.ForthLinked
