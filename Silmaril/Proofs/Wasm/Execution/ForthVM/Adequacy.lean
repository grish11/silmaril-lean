module

public import Silmaril.Wasm.Execution.ForthVM.Instance
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.SingleThreaded.Exec.InvokeRun
import Silmaril.Wasm.Execution.Core.Entry.Thms
import Silmaril.Wasm.Execution.Core.Intrinsic.Normalize.Thms
import Silmaril.Proofs.Wasm.Execution.ForthVM.Instance
import Silmaril.Proofs.Wasm.Execution.ForthVM.Execution

/-! Core typing, the named export, and the executable single-threaded interpreter. -/

public section
namespace Silmaril.Wasm.Execution.ForthVM.Proofs

open Core SingleThreaded SingleThreaded.Det

theorem store_ok : StoreOk store := by
  have h := instantiate (profile neverFail) divHost
  have empty : StoreOk ({} : Store Nat) := by constructor <;> simp
  obtain ⟨_, ⟨hs, _⟩, _⟩ := Instantiate.ok divHost_ok empty h
  exact hs

theorem invoke_typed (code input : Cell) :
    ConfigOk (invoke store 0 [.i32 code, .i32 input]) [.num (.int .i64)] := by
  obtain ⟨fi, ps, rs, hf, he, ok⟩ := Core.invoke_ok store_ok (Proofs.invoke_ok code input)
  have he' : Validation.Expand (defined entryType) entryType.toComp :=
    Game.FnType.expand_of_ofDefType? rfl
  cases hf
  cases Expand.det he he'
  exact ok

theorem invoke_safe (P : Numerics.Profile) (code input : Cell) :
    (Entry.policy P noHost [.num (.int .i64)]).SafeAt (invoke store 0 [.i32 code, .i32 input]) :=
  (Entry.policy_safe_and_may (fun {_ _} => Entry.noHost_preserves) (invoke_typed code input)).1

theorem invoke_finishes_iff (o : GrowOracle) (code input : Cell) (final : Config Nat) (r : Result) :
    Entry.Finishes (profile o) noHost (invoke store 0 [.i32 code, .i32 input]) final r ↔
      final = ⟨store, {}, vals [.i64 (spec code input)]⟩ ∧ r = .values [.i64 (spec code input)] := by
  have h : Entry.Finishes (profile o) noHost (invoke store 0 [.i32 code, .i32 input])
      ⟨store, {}, vals [.i64 (spec code input)]⟩ (.values [.i64 (spec code input)]) :=
    ⟨invoke_steps (profile o) noHost code input, rfl⟩
  exact ⟨fun path => Entry.finishes_unique path h, fun ⟨e, v⟩ => e.symm ▸ v.symm ▸ h⟩

theorem invoke_answer_iff (o : GrowOracle) (code input : Cell) (v : Answer) :
    (∃ final, Entry.Finishes (profile o) noHost (invoke store 0 [.i32 code, .i32 input])
      final (.values [.i64 v])) ↔ spec code input = v := by
  simp [invoke_finishes_iff, Val.i64, eq_comm]
  exact ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩

theorem invoke_not_diverges (o : GrowOracle) (code input : Cell) :
    ¬ Diverges (profile o) noHost (invoke store 0 [.i32 code, .i32 input]) :=
  Intrinsic.noHost_not_diverges_of_normal_form (invoke_steps (profile o) noHost code input)
    (fun _ => not_step_vals)

theorem runInvoke_complete (o : GrowOracle) (code input : Cell) :
    ∃ fuel, Exec.runInvoke? o fuel store 0 [.i32 code, .i32 input] =
      some (⟨store, {}, vals [.i64 (spec code input)]⟩, true, some (.values [.i64 (spec code input)])) :=
  Exec.InvokeRun.runInvoke?_complete store_ok (Proofs.invoke_ok code input)
    (invoke_steps (profile o) noHost code input) (fun _ => not_step_vals)

theorem export_may_iff (o : GrowOracle) (code input : Cell)
    (obs : Silmaril.Semantics.Operational.Outcome Intrinsic.Completion) :
    (Entry.rawExport (profile o) noHost [.num (.int .i64)]).May
      ⟨⟨store, modInst⟩, "eval", [.i32 code, .i32 input]⟩ obs ↔
      obs = Intrinsic.observeResult (.values [.i64 (spec code input)]) := by
  have agreement := (Entry.policy_safe_and_may (P := profile o) (host := noHost)
    (fun {_ _} => Entry.noHost_preserves) (invoke_typed code input)).2 obs
  constructor
  · rintro ⟨_, ⟨addr, lookup, rfl⟩, path⟩
    have ha : addr = 0 := Option.some.inj lookup.symm
    subst addr
    obtain ⟨f, r, hr, he⟩ := Entry.ordinary_may.mp (agreement.mp path)
    rw [(invoke_finishes_iff o code input f r).mp hr |>.2] at he
    exact he.symm
  · intro e
    refine ⟨_, ⟨0, rfl, rfl⟩, agreement.mpr (Entry.ordinary_may.mpr ?_)⟩
    exact ⟨_, _, ⟨invoke_steps (profile o) noHost code input, rfl⟩, e.symm⟩

end Silmaril.Wasm.Execution.ForthVM.Proofs
