module

public import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Typed.Profile
import Silmaril.Calculi.Forth.Typed.Thms

public section

namespace Silmaril.Proofs.Wasm.Execution.ForthFunctions.Typed

open Silmaril.Wasm Silmaril.Wasm.Execution
open Core SingleThreaded Silmaril.Wasm.Execution.ForthFunctions
open Silmaril.Wasm.Execution.ForthFunctions.Typed
open Silmaril.Calculi Forth.Typed

variable {H N : Type} {ready : Entry.Ready H} {s t : Core.Store H}
  {i j : List Cell} {ws : Forth.Code Val N String} {sig : Signatures N Cell}
  {rules : Rules N} {o : GrowOracle} {n fuel : Nat} {xs : List Val}
  {c : Forth.Effects.Config Val N String (World H)} {r : Forth.Effects.Result Val N String (World H)}

/-- The dictionary, flags and literal sorts do not depend on the live store. -/
private noncomputable def codeAt (t : Core.Store H) (f : HasType (system ready s) sig ws i j) :
    HasType (system ready t) sig ws i j := by
  induction f with
  | nil => exact .nil
  | cons word rest ih =>
    cases word with
    | lit a => exact .cons (.lit a) ih
    | prim pr => exact .cons (.prim pr) ih
    | call pr => exact .cons (.call pr) ih
    | branch flag l r => exact .cons (.branch flag l r) ih

private theorem frames_at {ks : List (Forth.Code Val N String)} (k : Frames (system ready s) sig ks i j) :
    Frames (system ready t) sig ks i j := by
  induction k with
  | nil => exact .nil
  | cons body _ ih => exact .cons (codeAt t body) ih

private theorem step_safe (hd : DictTyped (system ready ready.store) sig rules.dict)
    (hs : StoreOk c.world.store) (ext : Extend ready.store c.world.store)
    (ht : Forth.Typed.Ready (system ready c.world.store) sig c.state j)
    (h : Forth.Effects.Step rules (spec o ready.instance_) c r) : Safe ready sig j r := by
  cases h with
  | done =>
    obtain ⟨fit, code, kont⟩ := ht
    cases code; cases kont
    exact fit
  | ret =>
    obtain ⟨fit, code, kont⟩ := ht
    cases code
    cases kont with | cons next ks => exact .mk fit next ks
  | lit =>
    obtain ⟨fit, code, kont⟩ := ht
    cases code with | cons w rest =>
    cases w with | lit a =>
    exact .mk (.cons ((system ready _).literal _) fit) rest kont
  | call he =>
    obtain ⟨fit, code, kont⟩ := ht
    cases code with | cons w rest =>
    cases w with | call pr =>
    obtain ⟨body, found, ⟨typed⟩⟩ := hd.resolve pr
    cases Option.some.inj (found.symm.trans he)
    exact .mk fit (codeAt _ typed) (.cons rest kont)
  | unknown he =>
    obtain ⟨fit, code, kont⟩ := ht
    cases code with | cons w rest =>
    cases w with | call pr =>
    obtain ⟨_, found, _⟩ := hd.resolve pr
    cases found.symm.trans he
  | primOk h =>
    obtain ⟨fit, code, kont⟩ := ht
    cases code with | cons w rest =>
    cases w with | prim pr =>
    exact .mk (profile_safe hs ext pr fit h) (codeAt _ rest) (frames_at kont)
  | primError h =>
    obtain ⟨fit, code, kont⟩ := ht
    cases code with | cons w rest =>
    cases w with | prim pr =>
    exact profile_safe hs ext pr fit h
  | branch =>
    obtain ⟨fit, code, kont⟩ := ht
    cases code with | cons w rest =>
    cases w with | branch _ yes no =>
    cases fit with
    | cons _ tail =>
      split
      · exact .mk tail (.cons (.call yes) .nil) (.cons rest kont)
      · exact .mk tail (.cons (.call no) .nil) (.cons rest kont)
  | underflow =>
    obtain ⟨fit, code, kont⟩ := ht
    cases code with | cons w rest =>
    cases w with | branch _ _ _ =>
    cases fit

theorem runs_safe (hd : DictTyped (system ready ready.store) sig rules.dict)
    (hs : StoreOk c.world.store) (ext : Extend ready.store c.world.store)
    (ht : Forth.Typed.Ready (system ready c.world.store) sig c.state j)
    (h : Forth.Effects.Runs rules (spec o ready.instance_) n c r) : Safe ready sig j r := by
  induction h with
  | zero => exact ht
  | halt first => exact step_safe hd hs ext ht first
  | step first _ ih =>
    obtain ⟨valid, grows⟩ := runs_preserve hs (.step first .zero)
    exact ih valid (ext.trans grows) (step_safe hd hs ext ht first)

theorem run?_safe (hs : StoreOk ready.store) (hd : DictTyped (system ready ready.store) sig rules.dict)
    (code : HasType (system ready ready.store) sig ws i j) (fit : Fits (system ready ready.store) i xs)
    (h : run? rules o ready n fuel ws xs = some r) : Safe ready sig j r := by
  have hr : Forth.Effects.Within rules (spec o ready.instance_) n
      (.start ws xs ⟨ready.store, none⟩) r := (within_iff hs).mpr ⟨fuel, h⟩
  cases r with
  | inl _ =>
    obtain ⟨_, _, run⟩ := hr
    exact runs_safe hd hs (Extend.refl hs) (.mk fit code .nil) run
  | inr _ => exact runs_safe hd hs (Extend.refl hs) (.mk fit code .nil) hr

end Silmaril.Proofs.Wasm.Execution.ForthFunctions.Typed
