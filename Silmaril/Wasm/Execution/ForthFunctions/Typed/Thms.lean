module

public import Silmaril.Wasm.Execution.ForthFunctions.Typed.Defs
import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Typed.Safety

/-! # Safety of typed Forth with mutable Wasm stores -/

public section

namespace Silmaril.Wasm.Execution.ForthFunctions.Typed

open Core SingleThreaded Silmaril.Calculi Forth.Typed

section Profile

variable {H : Type} {ready : Entry.Ready H} {s t : Core.Store H} {name : String}
  {i j : List Cell} {st : State H} {o : GrowOracle}

/-- Every dictionary word in the resolved signature table has its advertised stack effect. -/
theorem exports_typed (test : Val → Bool) :
    DictTyped (system ready s) (signatures ready) (exportRules ready.instance_ test).dict :=
  Proofs.Wasm.Execution.ForthFunctions.Typed.exports_typed test

/-- A typed input always passes preflight, even after earlier calls extend the store. -/
theorem profile_admits (ext : Extend ready.store st.world.store)
    (pr : PrimType (system ready s) name i j)
    (fit : Fits (system ready st.world.store) i st.stack) :
    ∃ c, Admits ready.instance_ name st c ∧ pr.effect = effect c.target ∧
      Fits (system ready st.world.store) pr.tail c.tail :=
  Proofs.Wasm.Execution.ForthFunctions.Typed.profile_admits ext pr fit

/-- A Wasm failure remains possible, but unknown exports, underflow and bad operands are excluded. -/
theorem profile_safe {reply : Answer H} (hs : StoreOk st.world.store) (ext : Extend ready.store st.world.store)
    (pr : PrimType (system ready s) name i j)
    (fit : Fits (system ready st.world.store) i st.stack) (hr : spec o ready.instance_ name st reply) :
    match reply with
    | .ok out => Fits (system ready out.world.store) j out.stack
    | .error e out => e = .invalidOperand ∧ raised out :=
  Proofs.Wasm.Execution.ForthFunctions.Typed.profile_safe hs ext pr fit hr

end Profile

section Safety

variable {H N : Type} {ready : Entry.Ready H} {s t : Core.Store H}
  {i j : List Cell} {ws : Forth.Code Val N String} {sig : Signatures N Cell}
  {rules : Rules N} {o : GrowOracle} {n fuel : Nat} {xs : List Val}
  {c : Forth.Effects.Config Val N String (World H)} {r : Forth.Effects.Result Val N String (World H)}

/-- Preservation through dictionary recursion, return frames and store-changing primitives. -/
theorem runs_safe (hd : DictTyped (system ready ready.store) sig rules.dict)
    (hs : StoreOk c.world.store) (ext : Extend ready.store c.world.store)
    (ht : Forth.Typed.Ready (system ready c.world.store) sig c.state j)
    (h : Forth.Effects.Runs rules (spec o ready.instance_) n c r) : Safe ready sig j r :=
  Proofs.Wasm.Execution.ForthFunctions.Typed.runs_safe hd hs ext ht h

/-- Safety of the executable interpreter from a valid ready store. Neither budget must suffice. -/
theorem run?_safe (hs : StoreOk ready.store) (hd : DictTyped (system ready ready.store) sig rules.dict)
    (code : HasType (system ready ready.store) sig ws i j) (fit : Fits (system ready ready.store) i xs)
    (h : run? rules o ready n fuel ws xs = some r) : Safe ready sig j r :=
  Proofs.Wasm.Execution.ForthFunctions.Typed.run?_safe hs hd code fit h

end Safety

end Silmaril.Wasm.Execution.ForthFunctions.Typed
