module

public import Silmaril.Wasm.Execution.ForthFunctions.Spec

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions

open Silmaril.Wasm Silmaril.Wasm.Execution
open Core Validation SingleThreaded Silmaril.Wasm.Execution.ForthFunctions

variable {H : Type} {mi : ModuleInst} {name : String} {s t : Core.Store H} {f : Signature}
  {st : State H} {c : Call}

theorem resolve?_iff : resolve? mi s name = some f ↔ Resolves mi s name f := by
  constructor
  · simp only [resolve?, bind, Option.bind_eq_some_iff]
    rintro ⟨a, ha, fi, hf, ct, he, h⟩
    cases ct <;> cases h
    exact ⟨ha, fi, _, _, hf, Expand.iff.mpr he, rfl, rfl⟩
  · rcases f with ⟨a, ps, rs⟩
    rintro ⟨ha, fi, p, r, hf, he, rfl, rfl⟩
    simp [resolve?, ha, hf, Expand.iff.mp he]

theorem resolves_extend (hf : Resolves mi s name f) (he : Extend s t) :
    Resolves mi t name f := by
  obtain ⟨ha, fi, p, r, hi, h⟩ := hf
  obtain ⟨fi', hi', hfi⟩ := he.funcs.get hi
  exact ⟨ha, fi', p, r, hi', hfi.1 ▸ h.1, h.2⟩

theorem prepare_sound (h : prepare mi name st = .ok c) : Admits mi name st c := by
  unfold prepare at h
  split at h
  · cases h
  · rename_i f hf
    dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hv
        cases h
        exact ⟨resolve?_iff.mp hf, by simp, valsOk?_sound hv⟩
      · cases h

theorem prepare_complete (hs : StoreOk st.world.store) (h : Admits mi name st c) :
    prepare mi name st = .ok c := by
  obtain ⟨hf, hstack, hargs⟩ := h
  have hl : c.target.params.length = c.args.reverse.length := by simp [hargs.length_eq]
  simp [prepare, resolve?_iff.mpr hf, hstack, hl, valsOk?_complete hs hargs]

theorem admits_invokeOk (h : Admits mi name st c) :
    InvokeOk st.world.store c.target.address c.args := by
  obtain ⟨⟨_, fi, ps, rs, hf, he, hp, _⟩, _, hv⟩ := h
  exact ⟨fi, ps, rs, hf, he, hp ▸ hv⟩

end Silmaril.Proofs.Wasm.Execution.ForthFunctions
