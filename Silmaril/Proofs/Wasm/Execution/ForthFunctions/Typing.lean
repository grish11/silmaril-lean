module

public import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Boundary

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions

open Silmaril.Wasm Silmaril.Wasm.Execution
open Core Validation SingleThreaded Silmaril.Wasm.Execution.ForthFunctions

variable {H : Type} {mi : ModuleInst} {name : String} {st : State H} {c : Call}
  {P : Numerics.Profile} {host : HostSemantics H} {o : GrowOracle} {final : Config H} {r : Core.Result}

private theorem steps_preserve {source : Config H} {ts : List CValType}
    (hh : HostOk host) (ht : ConfigOk source ts) (run : Steps P host source final) :
    ConfigOk final ts ∧ Extend source.store final.store := by
  induction run with
  | refl => exact ⟨ht, Extend.refl ht.choose_spec.1.1⟩
  | tail _ step ih =>
    obtain ⟨ok, ext⟩ := step.preservation hh ih.1
    exact ⟨ok, ih.2.trans ext⟩

private theorem result_typed {ts : List CValType} (hs : ResultOk {} ts)
    (hc : ConfigOk final ts) (hr : final.code = r.toAdmin) : ResultTyped final.store r ts := by
  obtain ⟨C, state, code⟩ := hc
  rw [hr] at code
  cases r with
  | trap => trivial
  | throw a => exact code.exn_existsExn (by simp [Core.Result.toAdmin])
  | values vs =>
    obtain ⟨us, hv, sub⟩ := code.vals_inv (FrameOk.toTypeCtx_okReg state.1 state.2)
    exact valsTo_sub_valOk (fun _ _ h ht => state.valTo_valOk h ht)
      (ValsTo.of_valOk hv) sub hs

theorem invocation_typed (hh : HostOk host) (hs : StoreOk st.world.store)
    (ha : Admits mi name st c)
    (hr : Entry.Finishes P host (invoke st.world.store c.target.address c.args) final r) :
    StoreOk final.store ∧ Extend st.world.store final.store ∧ ResultTyped final.store r c.target.results := by
  obtain ⟨fi, ps, rs, hf, he, hc⟩ := invoke_ok hs (admits_invokeOk ha)
  have hd : TyOk {} fi.type := by
    cases hs.funcs fi (List.mem_of_getElem? hf) <;> assumption
  have same : resolve? mi st.world.store name = some ⟨c.target.address, ps.toList, rs.toList⟩ :=
    resolve?_iff.mpr ⟨ha.1.1, fi, ps, rs, hf, he, rfl, rfl⟩
  have eq := congrArg Signature.results (Option.some.inj ((resolve?_iff.mpr ha.1).symm.trans same))
  obtain ⟨ok, ext⟩ := steps_preserve hh hc hr.1
  rw [eq]
  exact ⟨ok.choose_spec.1.1, ext, result_typed (Core.Expand.resultOk hd he).2 ok hr.2⟩

theorem invocation_typed_noHost (hs : StoreOk st.world.store) (ha : Admits mi name st c)
    (hr : Entry.Finishes P Det.noHost (invoke st.world.store c.target.address c.args) final r) :
    StoreOk final.store ∧ Extend st.world.store final.store ∧ ResultTyped final.store r c.target.results :=
  invocation_typed divHost_ok hs ha ⟨Exec.EndToEnd.Steps.of_noHost divHost hr.1, hr.2⟩

theorem spec_preserves {reply : Answer H} (hs : StoreOk st.world.store) (h : spec o mi name st reply) :
    StoreOk (finalState reply).world.store ∧ Extend st.world.store (finalState reply).world.store := by
  cases h with
  | reject _ => exact ⟨hs, Extend.refl hs⟩
  | @invoke c final r ha hr =>
    obtain ⟨ok, ext, _⟩ := invocation_typed_noHost hs ha hr
    cases r <;> exact ⟨ok, ext⟩

theorem calls_iff {reply : Answer H} (hs : StoreOk st.world.store) (ha : Admits mi name st c) :
    Calls P host mi name st reply ↔
      ∃ final r, Entry.Finishes P host (invoke st.world.store c.target.address c.args) final r ∧
        reply = answer c.tail final.store r := by
  constructor
  · intro h
    cases h with
    | reject he => rw [prepare_complete hs ha] at he; cases he
    | invoke ha' hr =>
      cases Except.ok.inj ((prepare_complete hs ha).symm.trans (prepare_complete hs ha'))
      exact ⟨_, _, hr, rfl⟩
  · rintro ⟨_, _, hr, rfl⟩
    exact .invoke ha hr

theorem success_typed {after : State H} {tail : List CValType} (hs : StoreOk st.world.store)
    (ha : Admits mi name st c) (h : spec o mi name st (.ok after))
    (hv : List.Forall₂ (ValOk st.world.store) c.tail tail) :
    List.Forall₂ (ValOk after.world.store) after.stack (c.target.results.reverse ++ tail) := by
  obtain ⟨d, res, hr, eq⟩ := (calls_iff hs ha).mp h
  obtain ⟨_, ext, typed⟩ := invocation_typed_noHost hs ha hr
  cases res <;> cases eq
  exact List.rel_append (List.rel_reverse typed) (ValOk.forall₂_extend ext hv)

end Silmaril.Proofs.Wasm.Execution.ForthFunctions
