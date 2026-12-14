module

public import Silmaril.Wasm.Execution.ForthVM.Instance
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.SingleThreaded.Exec.InvokeRun
public import Silmaril.Wasm.Binary.Core.DecodeSound
import Silmaril.Proofs.Wasm.Execution.ForthVM.Instance
import Silmaril.Proofs.Wasm.Execution.ForthVM.Dispatch
import Silmaril.Proofs.Wasm.Execution.ForthVM.Actions
import Silmaril.Proofs.Wasm.Execution.ForthVM.Abstract
import Silmaril.Proofs.Wasm.Execution.ForthVM.Execution
import Silmaril.Proofs.Wasm.Execution.ForthVM.Adequacy

/-! # From Wasm bytes to a closed Forth interpreter instance -/

public section
namespace Silmaril.Wasm.Execution.ForthVM

theorem decode_eq : Binary.Core.decode? bytes = some ForthVM.module := Proofs.decode_eq

theorem encodes : Binary.Core.Encodes bytes.data.toList ForthVM.module :=
  Binary.Core.decode?_sound decode_eq

theorem validate_eq : Validation.validate? ForthVM.module = some moduleType := Proofs.validate_eq

theorem valid : Validation.ModuleOk ForthVM.module moduleType :=
  Validation.validate?_sound validate_eq

theorem isInstance : Game.IsInstance ForthVM.module moduleType scalar := Proofs.isInstance

/-- Instantiation at the empty store has no pending initialization or start code. -/
theorem instantiate (P : Numerics.Profile) (host : Core.HostSemantics Nat) :
    Core.Instantiate P host {} ForthVM.module [] ⟨store, ⟨[], modInst⟩, []⟩ :=
  Proofs.instantiate P host

theorem export_eq : Game.Accept.exportFunc? modInst "eval" = some 0 := rfl

/-! ## Composable entry and worker bodies -/

/-- Zero code terminates. No call or extension is reached. -/
theorem action_zero (st : Stack) : action 0 st = .answer (encode (some (.ok st.cells))) :=
  Proofs.action_zero st

/-- One nonterminal dispatch agrees with an abstract step for an arbitrary
remaining program. Capacity failure records the stack the abstract step would reach. -/
theorem action_word (c : Cell) (st : Stack) (tail : Code) (hc : c ≠ 0) :
    let mv := machine.step ⟨word (digit c) :: tail, st.cells, []⟩
    match action c st with
    | .next t => mv = .more ⟨tail, t.cells, []⟩
    | .external => digit c = 7 ∧ mv = .halt (.error .unknown)
    | .answer v =>
      (v = -2 ∧ mv = .halt (.error .underflow)) ∨
      (v = -3 ∧ ∃ q, mv = .more q ∧ 2 < q.stack.length) :=
  Proofs.action_word c st tail hc

theorem action_external_iff (c : Cell) (st : Stack) :
    action c st = .external ↔ digit c = 7 :=
  Proofs.action_external_iff c st

/-- A recursive call consumes one base-16 digit. -/
theorem remaining_lt {c : Cell} {n : Nat} (h : c.toNat < 16 ^ (n + 1)) :
    (remaining c).toNat < 16 ^ n :=
  Proofs.remaining_lt h

/-- The closed worker's three continuation cases, including the reserved word. -/
theorem action_correct (n : Nat) (c : Cell) (st : Stack) :
    encode (bounded (unpack (n + 1) c) st.cells) =
      match action c st with
      | .answer v => v
      | .next t => encode (bounded (unpack n (remaining c)) t.cells)
      | .external => -1 :=
  Proofs.action_correct n c st

section Linked

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s s' : Store H}
  {f f' : Frame} {c : Cell} {st : Stack} {idx : FuncIdx} {ext : Expr}

/-- Reduce the fixed dispatch prefix in any module with the four worker
parameters in the first locals. The selected continuation may change the
store and frame, return values, trap or throw. -/
theorem dispatch_steps {r : Result} (hf : f.locals.take 4 = (args c st).map some)
    (h : Steps P host ⟨s, f, resume idx ext c (action c st)⟩ ⟨s', f', r.toAdmin⟩) :
    Steps P host ⟨s, f, expression (dispatchCode idx ext)⟩ ⟨s', f', r.toAdmin⟩ :=
  Proofs.dispatch_steps hf h

/-- The first two locals of the entry frame seed a singleton data stack. -/
theorem entry_steps {x : Cell} {dest : Config H}
    (hf : f.locals.take 2 = [some (.i32 c), some (.i32 x)])
    (h : Steps P host ⟨s, f, vals (args c (.one x)) ++ [.plain (.call idx)]⟩ dest) :
    Steps P host ⟨s, f, expression (entryBody idx)⟩ dest :=
  Proofs.entry_steps hf h

end Linked

/-! ## Comparison with the unbounded Forth machine -/

section Abstract

open Silmaril.Calculi

/-- On every admitted run, `bounded` preserves the complete Forth outcome,
including faults and stacks of any admitted final depth. -/
theorem bounded_some_iff {is : Code} {xs : List Cell} {r : Forth.Outcome Cell} :
    bounded is xs = some r ↔ Fits ⟨is, xs, []⟩ ∧ Forth.Eval machine ⟨is, xs, []⟩ r :=
  Proofs.bounded_some_iff

theorem bounded_none_iff {is : Code} {xs : List Cell} :
    bounded is xs = none ↔ ¬ Fits ⟨is, xs, []⟩ :=
  Proofs.bounded_none_iff

/-- A capacity refusal is equivalent to an actual visit to an oversized stack.
The path may be empty when the supplied initial stack already exceeds capacity. -/
theorem bounded_none_iff_overflow {is : Code} {xs : List Cell} :
    bounded is xs = none ↔ ∃ t, Relation.ReflTransGen (fun a b => machine.step a = .more b)
      ⟨is, xs, []⟩ t ∧ 2 < t.stack.length :=
  Proofs.bounded_none_iff_overflow

/-- The generic Forth fault `invalidOperand` is unreachable with integer cells. -/
theorem eval_ne_invalidOperand {q : State} {r : Forth.Outcome Cell}
    (ev : Forth.Eval machine q r) : r ≠ .error .invalidOperand :=
  Proofs.eval_ne_invalidOperand ev

/-! The signed i64 results distinguish all four refusals from every unsigned cell.
The `Fits` premises on faults enforce the precedence of an earlier capacity violation. -/

theorem spec_value_iff (code input x : Cell) :
    spec code input = x.setWidth 64 ↔ Fits ⟨unpack 8 code, [input], []⟩ ∧
      Forth.Eval machine ⟨unpack 8 code, [input], []⟩ (.ok [x]) :=
  (Proofs.spec_iff code input).1 x

theorem spec_unknown_iff (code input : Cell) :
    spec code input = -1 ↔ Fits ⟨unpack 8 code, [input], []⟩ ∧
      Forth.Eval machine ⟨unpack 8 code, [input], []⟩ (.error .unknown) :=
  (Proofs.spec_iff code input).2.1

theorem spec_underflow_iff (code input : Cell) :
    spec code input = -2 ↔ Fits ⟨unpack 8 code, [input], []⟩ ∧
      Forth.Eval machine ⟨unpack 8 code, [input], []⟩ (.error .underflow) :=
  (Proofs.spec_iff code input).2.2.1

theorem spec_overflow_iff (code input : Cell) :
    spec code input = -3 ↔ ∃ t, Relation.ReflTransGen (fun a b => machine.step a = .more b)
      ⟨unpack 8 code, [input], []⟩ t ∧ 2 < t.stack.length :=
  (Proofs.spec_iff code input).2.2.2.1

theorem spec_depth_iff (code input : Cell) :
    spec code input = -4 ↔ Fits ⟨unpack 8 code, [input], []⟩ ∧
      ∃ xs, Forth.Eval machine ⟨unpack 8 code, [input], []⟩ (.ok xs) ∧ xs.length ≠ 1 :=
  (Proofs.spec_iff code input).2.2.2.2

end Abstract

/-! ## Closed invocation -/

theorem invoke_ok (code input : Cell) : Core.InvokeOk store 0 [.i32 code, .i32 input] :=
  Proofs.invoke_ok code input

/-- For every pair of i32 arguments, invoking the instantiated export reaches
one i64 value and returns to the original store and empty caller frame. -/
theorem invoke_steps (P : Numerics.Profile) (host : Core.HostSemantics Nat) (code input : Cell) :
    Core.Steps P host (Core.invoke store 0 [.i32 code, .i32 input])
      ⟨store, {}, Core.vals [.i64 (spec code input)]⟩ :=
  Proofs.invoke_steps P host code input

section Adequacy

open Core SingleThreaded SingleThreaded.Det

/-- The module publishes this instance without running any initialization code. -/
theorem ready (P : Numerics.Profile) (host : HostSemantics Nat) :
    Entry.ReadyAfter P host ⟨{}, ForthVM.module, []⟩ ⟨store, modInst⟩ :=
  ⟨_, _, instantiate P host, ⟨.refl, rfl⟩, rfl⟩

theorem store_ok : StoreOk store := Proofs.store_ok

theorem invoke_typed (code input : Cell) :
    ConfigOk (invoke store 0 [.i32 code, .i32 input]) [.num (.int .i64)] :=
  Proofs.invoke_typed code input

/-- No host-free path violates the Core typing policy, at any numeric profile. -/
theorem invoke_safe (P : Numerics.Profile) (code input : Cell) :
    (Entry.policy P noHost [.num (.int .i64)]).SafeAt (invoke store 0 [.i32 code, .i32 input]) :=
  Proofs.invoke_safe P code input

/-- Exact result and final configuration under the deterministic numeric
profile with any grow oracle and no host transitions. -/
theorem invoke_finishes_iff (o : GrowOracle) (code input : Cell) (final : Config Nat) (r : Result) :
    Entry.Finishes (profile o) noHost (invoke store 0 [.i32 code, .i32 input]) final r ↔
      final = ⟨store, {}, vals [.i64 (spec code input)]⟩ ∧ r = .values [.i64 (spec code input)] :=
  Proofs.invoke_finishes_iff o code input final r

theorem invoke_answer_iff (o : GrowOracle) (code input : Cell) (v : Answer) :
    (∃ final, Entry.Finishes (profile o) noHost (invoke store 0 [.i32 code, .i32 input])
      final (.values [.i64 v])) ↔ spec code input = v :=
  Proofs.invoke_answer_iff o code input v

/-- Core returns an unsigned cell exactly when the unbounded Forth machine
returns that singleton stack without exceeding capacity. -/
theorem invoke_value_iff (o : GrowOracle) (code input x : Cell) :
    (∃ final, Entry.Finishes (profile o) noHost (invoke store 0 [.i32 code, .i32 input])
      final (.values [.i64 (x.setWidth 64)])) ↔ Fits ⟨unpack 8 code, [input], []⟩ ∧
      Calculi.Forth.Eval machine ⟨unpack 8 code, [input], []⟩ (.ok [x]) :=
  (invoke_answer_iff o code input _).trans (spec_value_iff code input x)

theorem invoke_not_diverges (o : GrowOracle) (code input : Cell) :
    ¬ Diverges (profile o) noHost (invoke store 0 [.i32 code, .i32 input]) :=
  Proofs.invoke_not_diverges o code input

/-- Adequacy for the actual named entry, including lookup and the typing policy. -/
theorem export_may_iff (o : GrowOracle) (code input : Cell)
    (obs : Silmaril.Semantics.Operational.Outcome Intrinsic.Completion) :
    (Entry.rawExport (profile o) noHost [.num (.int .i64)]).May
      ⟨⟨store, modInst⟩, "eval", [.i32 code, .i32 input]⟩ obs ↔
      obs = Intrinsic.observeResult (.values [.i64 (spec code input)]) :=
  Proofs.export_may_iff o code input obs

/-- The ordinary Core interpreter stops at the proved result with sufficient
fuel. The theorem does not give a uniform bound on Core steps. -/
theorem runInvoke_complete (o : GrowOracle) (code input : Cell) :
    ∃ fuel, Exec.runInvoke? o fuel store 0 [.i32 code, .i32 input] =
      some (⟨store, {}, vals [.i64 (spec code input)]⟩, true, some (.values [.i64 (spec code input)])) :=
  Proofs.runInvoke_complete o code input

end Adequacy

end Silmaril.Wasm.Execution.ForthVM
