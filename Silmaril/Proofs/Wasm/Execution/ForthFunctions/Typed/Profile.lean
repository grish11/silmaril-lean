module

public import Silmaril.Wasm.Execution.ForthFunctions.Typed.Defs
public import Silmaril.Wasm.Execution.ForthFunctions.Thms

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions.Typed

open Silmaril.Wasm Silmaril.Wasm.Execution
open Core Validation SingleThreaded Silmaril.Wasm.Execution.ForthFunctions
open Silmaril.Wasm.Execution.ForthFunctions.Typed
open Silmaril.Calculi Forth.Typed

variable {H : Type} {ready : Entry.Ready H} {s t : Core.Store H} {name : String}
  {i j : List Cell} {st : State H} {o : GrowOracle}

theorem exports_typed (test : Val → Bool) :
    DictTyped (system ready s) (signatures ready) (exportRules ready.instance_ test).dict := by
  intro name e he
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp he
  have hr := resolve?_iff.mp hf
  refine ⟨[.prim name], by simp [exportRules, hr.1], ?_⟩
  exact ⟨.cons (.prim ⟨effect f, ⟨f, hr, rfl⟩, [], by simp, by simp⟩) .nil⟩

private theorem extend_fits {xs : List Val} (ext : Extend s t) (fit : Fits (system ready s) i xs) :
    Fits (system ready t) i xs := by
  induction fit with
  | nil => exact .nil
  | @cons ty _ _ _ h _ ih =>
    cases ty with
    | none => exact .cons trivial ih
    | some _ => exact .cons (ValOk.extend ext h) ih

private theorem split_fits {xs : List Val} {ts : List CValType}
    (fit : Fits (system ready s) (ts.map some ++ i) xs) :
    ∃ args tail, xs = args ++ tail ∧ List.Forall₂ (ValOk s) args ts ∧ Fits (system ready s) i tail := by
  induction ts generalizing xs with
  | nil => exact ⟨[], xs, rfl, .nil, fit⟩
  | cons ty ts ih =>
    cases fit with
    | @cons _ v _ _ h rest =>
      obtain ⟨args, tail, rfl, ha, ht⟩ := ih rest
      exact ⟨v :: args, tail, rfl, .cons h ha, ht⟩

private theorem join_fits {xs tail : List Val} {ts : List CValType}
    (hv : List.Forall₂ (ValOk s) xs ts) (ht : Fits (system ready s) i tail) :
    Fits (system ready s) (ts.map some ++ i) (xs ++ tail) := by
  induction hv with
  | nil => exact ht
  | cons h _ ih => exact .cons h ih

theorem profile_admits (ext : Extend ready.store st.world.store)
    (pr : PrimType (system ready s) name i j)
    (fit : Fits (system ready st.world.store) i st.stack) :
    ∃ c, Admits ready.instance_ name st c ∧ pr.effect = effect c.target ∧
      Fits (system ready st.world.store) pr.tail c.tail := by
  obtain ⟨f, hf, he⟩ := pr.valid
  rw [pr.input, he] at fit
  obtain ⟨args, tail, eq, hv, ht⟩ := split_fits fit
  refine ⟨⟨f, args.reverse, tail⟩, ⟨resolves_extend hf ext, by simpa using eq, ?_⟩, he, ht⟩
  simpa using List.rel_reverse hv

theorem profile_safe {reply : Answer H} (hs : StoreOk st.world.store) (ext : Extend ready.store st.world.store)
    (pr : PrimType (system ready s) name i j)
    (fit : Fits (system ready st.world.store) i st.stack) (hr : spec o ready.instance_ name st reply) :
    match reply with
    | .ok out => Fits (system ready out.world.store) j out.stack
    | .error e out => e = .invalidOperand ∧ raised out := by
  obtain ⟨c, ha, he, ht⟩ := profile_admits ext pr fit
  obtain ⟨d, res, run, rfl⟩ := (calls_iff hs ha).mp hr
  obtain ⟨_, grows, typed⟩ := invocation_typed_noHost hs ha run
  cases res with
  | values vs =>
    rw [pr.output, he]
    exact join_fits (List.rel_reverse typed) (extend_fits grows ht)
  | trap => exact ⟨rfl, .inl rfl⟩
  | throw a =>
    obtain ⟨exn, h⟩ := typed
    exact ⟨rfl, .inr ⟨a, exn, rfl, h⟩⟩

end Silmaril.Proofs.Wasm.Execution.ForthFunctions.Typed
