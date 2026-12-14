module

public import Silmaril.Calculi.Forth.Effects.Thms
public import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Execution
public import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Typing

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions

open Silmaril.Wasm Silmaril.Wasm.Execution
open Core SingleThreaded Silmaril.Wasm.Execution.ForthFunctions
open Silmaril.Calculi.Forth

variable {H N : Type} {mi : ModuleInst} {o : GrowOracle} {rules : Rules N} {steps fuel : Nat}
  {c : Effects.Config Val N String (World H)} {r : Effects.Result Val N String (World H)}

private abbrev bounded (o : GrowOracle) (mi : ModuleInst) (fuel : Nat) :=
  Effects.Support.optional.spec (handler (H := H) o mi fuel)

private theorem step_preserves (h : Effects.Step rules (spec o mi) c r) (hs : StoreOk c.world.store) :
    StoreOk r.world.store ∧ Extend c.world.store r.world.store := by
  cases h with
  | primOk h => exact spec_preserves hs h
  | primError h => exact spec_preserves hs h
  | _ => exact ⟨hs, Extend.refl hs⟩

theorem runs_preserve (hs : StoreOk c.world.store) (h : Effects.Runs rules (spec o mi) steps c r) :
    StoreOk r.world.store ∧ Extend c.world.store r.world.store := by
  induction h with
  | zero => exact ⟨hs, Extend.refl hs⟩
  | halt h => exact step_preserves h hs
  | step h _ ih =>
    obtain ⟨ht, e⟩ := step_preserves h hs
    obtain ⟨hu, e'⟩ := ih ht
    exact ⟨hu, e.trans e'⟩

private theorem step_sound (h : Effects.Step rules (bounded o mi fuel) c r) (hs : StoreOk c.world.store) :
    Effects.Step rules (spec o mi) c r := by
  cases h with
  | primOk h => exact .primOk (handler_sound hs h)
  | primError h => exact .primError (handler_sound hs h)
  | call h => exact .call h
  | unknown h => exact .unknown h
  | _ => constructor

private theorem runs_sound (h : Effects.Runs rules (bounded o mi fuel) steps c r) (hs : StoreOk c.world.store) :
    Effects.Runs rules (spec o mi) steps c r := by
  induction h with
  | zero => exact .zero
  | halt h => exact .halt (step_sound h hs)
  | step h _ ih =>
    have first := step_sound h hs
    exact .step first (ih (step_preserves first hs).1)

private theorem step_complete (h : Effects.Step rules (spec o mi) c r) (hs : StoreOk c.world.store) :
    ∃ k, ∀ fuel ≥ k, Effects.Step rules (bounded o mi fuel) c r := by
  cases h with
  | primOk h =>
    obtain ⟨k, hk⟩ := handler_complete hs h
    exact ⟨k, fun _ le => .primOk (handler_mono hk le)⟩
  | primError h =>
    obtain ⟨k, hk⟩ := handler_complete hs h
    exact ⟨k, fun _ le => .primError (handler_mono hk le)⟩
  | call h => exact ⟨0, fun _ _ => .call h⟩
  | unknown h => exact ⟨0, fun _ _ => .unknown h⟩
  | _ => exact ⟨0, fun _ _ => by constructor⟩

private theorem runs_complete (h : Effects.Runs rules (spec o mi) steps c r) (hs : StoreOk c.world.store) :
    ∃ k, ∀ fuel ≥ k, Effects.Runs rules (bounded o mi fuel) steps c r := by
  induction h with
  | zero => exact ⟨0, fun _ _ => .zero⟩
  | halt h =>
    obtain ⟨k, hk⟩ := step_complete h hs
    exact ⟨k, fun fuel le => .halt (hk fuel le)⟩
  | step h _ ih =>
    obtain ⟨k, hk⟩ := step_complete h hs
    obtain ⟨j, hj⟩ := ih (step_preserves h hs).1
    exact ⟨max k j, fun fuel le => .step (hk fuel ((le_max_left ..).trans le))
      (hj fuel ((le_max_right ..).trans le))⟩

theorem within_iff (hs : StoreOk c.world.store) :
    Effects.Within rules (spec o mi) steps c r ↔
      ∃ fuel, Effects.runM rules (handler o mi fuel) steps c = some r := by
  constructor
  · intro h
    cases r with
    | inl reply =>
      obtain ⟨n, le, run⟩ := h
      obtain ⟨k, hk⟩ := runs_complete run hs
      exact ⟨k, (Effects.runM_iff .optional _).mp ⟨n, le, hk k le_rfl⟩⟩
    | inr d =>
      obtain ⟨k, hk⟩ := runs_complete h hs
      exact ⟨k, (Effects.runM_iff .optional _).mp (hk k le_rfl)⟩
  · rintro ⟨fuel, h⟩
    have hw := (Effects.runM_iff .optional (handler o mi fuel)).mpr h
    cases r with
    | inl reply =>
      obtain ⟨n, le, run⟩ := hw
      exact ⟨n, le, runs_sound run hs⟩
    | inr d => exact runs_sound hw hs

theorem exec_iff (hs : StoreOk c.world.store) {reply : Answer H} :
    Effects.Exec rules (spec o mi) c reply ↔
      ∃ steps fuel, Effects.runM rules (handler o mi fuel) steps c = some (.inl reply) := by
  constructor
  · rintro ⟨n, run⟩
    exact ⟨n, (within_iff hs).mp ⟨n, le_rfl, run⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨k, _, run⟩ := (within_iff hs).mpr h
    exact ⟨k, run⟩

end Silmaril.Proofs.Wasm.Execution.ForthFunctions
