module

public import Silmaril.Wasm.Execution.ForthVM.Instance
import Silmaril.Proofs.Wasm.Execution.ForthVM.Actions
import Silmaril.Proofs.Wasm.Execution.ForthVM.Dispatch
import Silmaril.Wasm.Execution.Core.Properties

/-! Evaluation of the recursive worker and the named entry in the allocated store. -/

public section
namespace Silmaril.Wasm.Execution.ForthVM.Proofs

open Core Numerics Validation

variable {P : Profile} {host : HostSemantics Nat}

private theorem entry_expand : Expand (defined entryType) entryType.toComp :=
  Game.FnType.expand_of_ofDefType? rfl

private theorem worker_expand : Expand (defined workerType) workerType.toComp :=
  Game.FnType.expand_of_ofDefType? rfl

theorem invoke_ok (code input : Cell) : InvokeOk store 0 [.i32 code, .i32 input] :=
  ⟨_, _, _, rfl, entry_expand, .cons (.num _) (.cons (.num _) .nil)⟩

private theorem framed {f fi : Frame} {body : Expr} {v : Answer}
    (h : Steps P host ⟨store, fi, expression body⟩ ⟨store, fi, vals [.i64 v]⟩) :
    Steps P host ⟨store, f, [.frame 1 fi [.label 1 [] (expression body)]]⟩
      ⟨store, f, vals [.i64 v]⟩ :=
  (Steps.frame ((Steps.label h).tail .labelVals)).tail (.frameVals rfl)

private theorem call_worker {f : Frame} {c : Cell} {st : Stack} {v : Answer}
    (hm : f.module = modInst)
    (h : Steps P host ⟨store, Frame.forCall modInst (args c st) [], expression worker.body⟩
      ⟨store, Frame.forCall modInst (args c st) [], vals [.i64 v]⟩) :
    Steps P host ⟨store, f, vals (args c st) ++ [.plain (.call ⟨1⟩)]⟩
      ⟨store, f, vals [.i64 v]⟩ := by
  have call : Step P host ⟨store, f, [.plain (.call ⟨1⟩)]⟩
      ⟨store, f, [.ref (.func 1), .callRefType (defined workerType)]⟩ :=
    .call (fi := ⟨defined workerType, modInst, .wasm worker⟩) (by rw [hm]; rfl) rfl
  have lift := Steps.ctxtInstrs (vs := args c st) (rest := []) call.steps
  simp only [List.append_nil] at lift
  apply Relation.ReflTransGen.trans lift
  apply Relation.ReflTransGen.head _ (framed h)
  exact .callRefFunc (fi := ⟨defined workerType, modInst, .wasm worker⟩)
    (code := worker) (c := .callRefType (defined workerType)) (vs := args c st) trivial rfl worker_expand rfl rfl

private theorem worker_steps (n : Nat) (c : Cell) (st : Stack) (hc : c.toNat < 16 ^ n) :
    let f := Frame.forCall modInst (args c st) []
    Steps P host ⟨store, f, expression worker.body⟩
      ⟨store, f, vals [.i64 (encode (bounded (unpack n c) st.cells))]⟩ := by
  induction n generalizing c st with
  | zero =>
    have hz : c = 0 := BitVec.eq_of_toNat_eq (by simpa using hc)
    subst c
    apply dispatch_steps (st := st) (c := 0) (r := .values [_]) rfl
    rw [action_zero]
    cases st <;> exact .refl
  | succ n ih =>
    dsimp only
    rw [action_correct]
    apply dispatch_steps (st := st) (c := c) (r := .values [_]) rfl
    cases action c st with
    | answer _ | external => exact .refl
    | next t => exact call_worker rfl (ih (remaining c) t (remaining_lt hc))

theorem invoke_steps (P : Profile) (host : HostSemantics Nat) (code input : Cell) :
    Steps P host (invoke store 0 [.i32 code, .i32 input])
      ⟨store, {}, vals [.i64 (spec code input)]⟩ := by
  let vs := [Val.i32 code, Val.i32 input]
  let f := Frame.forCall modInst vs []
  have body : Steps P host ⟨store, f, expression entry.body⟩
      ⟨store, f, vals [.i64 (spec code input)]⟩ := by
    apply entry_steps (c := code) (x := input) rfl
    exact call_worker rfl (worker_steps 8 code (.one input) code.isLt)
  apply Relation.ReflTransGen.head _ (framed body)
  exact .callRefFunc (fi := ⟨defined entryType, modInst, .wasm entry⟩)
    (code := entry) (c := .callRefType (defined entryType)) (vs := vs) trivial rfl entry_expand rfl rfl

end Silmaril.Wasm.Execution.ForthVM.Proofs
