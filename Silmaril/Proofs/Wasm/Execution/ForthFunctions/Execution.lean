module

public import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Boundary
import Silmaril.Wasm.Behaviour.Refinement.Interpreter
import Silmaril.Wasm.Execution.Core.Properties

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions

open Silmaril.Wasm Silmaril.Wasm.Execution
open Core Validation SingleThreaded Silmaril.Wasm.Execution.ForthFunctions
open Exec Exec.InvokeRun Exec.CheckedRun Exec.BehaviourRefinement

variable {H : Type} {mi : ModuleInst} {o : GrowOracle} {n k : Nat}
  {name : String} {st : State H} {reply : Answer H}

theorem start?_sound {input : Entry.ModuleInput H} {ready : Entry.Ready H}
    (hs : StoreOk input.store) (h : start? o n input = some ready) :
    (∃ mt, ModuleOk input.module_ mt ∧ List.Forall₂ (ExternAddrOk input.store) input.imports mt.imports) ∧
    Entry.ReadyAfter (profile o) Det.noHost input ready ∧ StoreOk ready.store := by
  unfold start? at h
  split at h
  · rename_i final hr
    cases h
    obtain ⟨hv, _⟩ := runChecked?_inv hr
    obtain ⟨init, hi, run⟩ := runChecked?_steps_noHost hs hr
    obtain ⟨source, allocate, prep⟩ :=
      instantiateInit?_sound (P := profile o) (host := Det.noHost) hv hi
    obtain ⟨_, ⟨_, hst, _⟩, hc⟩ := runChecked?_sound hs hr
    have steps : Steps (profile o) Det.noHost source final := prep.trans run
    obtain ⟨es, is_, hm, hx⟩ := hv
    exact ⟨⟨⟨is_, es⟩, hm, hx⟩,
      ⟨source, final, allocate, ⟨steps, hc _ rfl⟩, by rw [steps.frame_module]⟩, hst.1⟩
  · cases h

theorem start?_complete {input : Entry.ModuleInput H} {mt : CModuleType} {init final : Config H}
    (hs : StoreOk input.store) (hm : validate? input.module_ = some mt)
    (hx : List.Forall₂ (ExternAddrOk input.store) input.imports mt.imports)
    (hi : instantiateInit? input.store input.module_ input.imports = some init)
    (hr : Entry.Finishes (profile o) Det.noHost init final (.values [])) :
    ∃ n, start? o n input = some ⟨final.store, init.frame.module⟩ := by
  obtain ⟨n, hn⟩ := runChecked?_complete hs hm hx hi hr.1 (fun _ => not_step_of_terminal ⟨_, hr.2⟩)
  refine ⟨n, ?_⟩
  simp [start?, hn, outcome?_eq_some_of_code hr.2, hr.1.frame_module]

theorem handler_sound (hs : StoreOk st.world.store)
    (h : handler o mi n name st = some reply) : spec o mi name st reply := by
  unfold handler at h
  split at h
  · rename_i e he
    cases h
    exact .reject he
  · rename_i c hc
    split at h
    · rename_i final r hr
      cases h
      have ha := prepare_sound hc
      obtain ⟨steps, _, code⟩ := runInvoke?_steps_nf hs (admits_invokeOk ha) hr
      exact .invoke ha ⟨steps, code⟩
    · cases h

theorem handler_complete (hs : StoreOk st.world.store) (h : spec o mi name st reply) :
    ∃ n, handler o mi n name st = some reply := by
  cases h with
  | reject he => exact ⟨0, by simp [handler, he]⟩
  | invoke ha hr =>
    obtain ⟨n, hn⟩ := runInvoke?_complete hs (admits_invokeOk ha) hr.1
      (fun _ => not_step_of_terminal ⟨_, hr.2⟩)
    exact ⟨n, by simp [handler, prepare_complete hs ha, hn, outcome?_eq_some_of_code hr.2]⟩

theorem handler_mono (h : handler o mi n name st = some reply) (le : n ≤ k) :
    handler o mi k name st = some reply := by
  unfold handler at *
  split at h
  · rename_i e he
    simpa [he] using h
  · rename_i c hc
    split at h
    · rename_i final r hr
      simpa [hc, runInvoke?_mono hr le] using h
    · cases h

end Silmaril.Proofs.Wasm.Execution.ForthFunctions
