module

public import Silmaril.Wasm.Execution.ForthFunctions.Spec
public import Silmaril.Calculi.Forth.Effects.Models
import Silmaril.Proofs.Wasm.Execution.ForthFunctions.Programs

/-! # Checked startup, typed calls and adequacy of Forth with Wasm primitives -/

public section

namespace Silmaril.Wasm.Execution.ForthFunctions

open Core Validation SingleThreaded Silmaril.Calculi.Forth

section Boundary

variable {H : Type} {mi : ModuleInst} {name : String} {s t : Core.Store H} {f : Signature}
  {st : State H} {c : Call}

theorem resolve?_iff : resolve? mi s name = some f ↔ Resolves mi s name f :=
  Proofs.Wasm.Execution.ForthFunctions.resolve?_iff

/-- A signature resolved once is still valid after store extension. -/
theorem resolves_extend (hf : Resolves mi s name f) (he : Extend s t) :
    Resolves mi t name f :=
  Proofs.Wasm.Execution.ForthFunctions.resolves_extend hf he

theorem prepare_sound (h : prepare mi name st = .ok c) : Admits mi name st c :=
  Proofs.Wasm.Execution.ForthFunctions.prepare_sound h

theorem prepare_complete (hs : StoreOk st.world.store) (h : Admits mi name st c) :
    prepare mi name st = .ok c :=
  Proofs.Wasm.Execution.ForthFunctions.prepare_complete hs h

theorem admits_invokeOk (h : Admits mi name st c) :
    InvokeOk st.world.store c.target.address c.args :=
  Proofs.Wasm.Execution.ForthFunctions.admits_invokeOk h

end Boundary

section Execution

variable {H : Type} {mi : ModuleInst} {o : GrowOracle} {n k : Nat}
  {name : String} {st : State H} {reply : Answer H}

/-- Successful startup validates the module and imports and reaches the ready store in Core. -/
theorem start?_sound {input : Entry.ModuleInput H} {ready : Entry.Ready H}
    (hs : StoreOk input.store) (h : start? o n input = some ready) :
    (∃ mt, ModuleOk input.module_ mt ∧ List.Forall₂ (ExternAddrOk input.store) input.imports mt.imports) ∧
    Entry.ReadyAfter (profile o) Det.noHost input ready ∧ StoreOk ready.store :=
  Proofs.Wasm.Execution.ForthFunctions.start?_sound hs h

/-- Completeness from the configuration produced by executable initialization. -/
theorem start?_complete {input : Entry.ModuleInput H} {mt : CModuleType} {init final : Config H}
    (hs : StoreOk input.store) (hm : validate? input.module_ = some mt)
    (hx : List.Forall₂ (ExternAddrOk input.store) input.imports mt.imports)
    (hi : instantiateInit? input.store input.module_ input.imports = some init)
    (hr : Entry.Finishes (profile o) Det.noHost init final (.values [])) :
    ∃ n, start? o n input = some ⟨final.store, init.frame.module⟩ :=
  Proofs.Wasm.Execution.ForthFunctions.start?_complete hs hm hx hi hr

theorem handler_sound (hs : StoreOk st.world.store)
    (h : handler o mi n name st = some reply) : spec o mi name st reply :=
  Proofs.Wasm.Execution.ForthFunctions.handler_sound hs h

theorem handler_complete (hs : StoreOk st.world.store) (h : spec o mi name st reply) :
    ∃ n, handler o mi n name st = some reply :=
  Proofs.Wasm.Execution.ForthFunctions.handler_complete hs h

theorem handler_mono (h : handler o mi n name st = some reply) (le : n ≤ k) :
    handler o mi k name st = some reply :=
  Proofs.Wasm.Execution.ForthFunctions.handler_mono h le

end Execution

section Typing

variable {H : Type} {mi : ModuleInst} {name : String} {st : State H} {c : Call}
  {P : Numerics.Profile} {host : HostSemantics H} {o : GrowOracle} {final : Config H} {r : Core.Result}

/-- Values have the resolved result types. A thrown address exists in the final store. -/
theorem invocation_typed (hh : HostOk host) (hs : StoreOk st.world.store)
    (ha : Admits mi name st c)
    (hr : Entry.Finishes P host (invoke st.world.store c.target.address c.args) final r) :
    StoreOk final.store ∧ Extend st.world.store final.store ∧ ResultTyped final.store r c.target.results :=
  Proofs.Wasm.Execution.ForthFunctions.invocation_typed hh hs ha hr

theorem invocation_typed_noHost (hs : StoreOk st.world.store) (ha : Admits mi name st c)
    (hr : Entry.Finishes P Det.noHost (invoke st.world.store c.target.address c.args) final r) :
    StoreOk final.store ∧ Extend st.world.store final.store ∧ ResultTyped final.store r c.target.results :=
  Proofs.Wasm.Execution.ForthFunctions.invocation_typed_noHost hs ha hr

theorem spec_preserves {reply : Answer H} (hs : StoreOk st.world.store) (h : spec o mi name st reply) :
    StoreOk (finalState reply).world.store ∧ Extend st.world.store (finalState reply).world.store :=
  Proofs.Wasm.Execution.ForthFunctions.spec_preserves hs h

/-- An admitted call can only finish by actual invocation, under any Core profile and host. -/
theorem calls_iff {reply : Answer H} (hs : StoreOk st.world.store) (ha : Admits mi name st c) :
    Calls P host mi name st reply ↔
      ∃ final r, Entry.Finishes P host (invoke st.world.store c.target.address c.args) final r ∧
        reply = answer c.tail final.store r :=
  Proofs.Wasm.Execution.ForthFunctions.calls_iff hs ha

/-- A successful invocation returns a typed prefix and preserves the typed suffix. -/
theorem success_typed {after : State H} {tail : List CValType} (hs : StoreOk st.world.store)
    (ha : Admits mi name st c) (h : spec o mi name st (.ok after))
    (hv : List.Forall₂ (ValOk st.world.store) c.tail tail) :
    List.Forall₂ (ValOk after.world.store) after.stack (c.target.results.reverse ++ tail) :=
  Proofs.Wasm.Execution.ForthFunctions.success_typed hs ha h hv

end Typing

section Programs

variable {H N : Type} {mi : ModuleInst} {o : GrowOracle} {rules : Rules N} {steps fuel : Nat}
  {c : Effects.Config Val N String (World H)} {r : Effects.Result Val N String (World H)}

theorem runs_preserve (hs : StoreOk c.world.store) (h : Effects.Runs rules (spec o mi) steps c r) :
    StoreOk r.world.store ∧ Extend c.world.store r.world.store :=
  Proofs.Wasm.Execution.ForthFunctions.runs_preserve hs h

/-- Exact observation at a fixed Forth budget, with a uniform fuel bound for Wasm calls. -/
theorem within_iff (hs : StoreOk c.world.store) :
    Effects.Within rules (spec o mi) steps c r ↔
      ∃ fuel, Effects.runM rules (handler o mi fuel) steps c = some r :=
  Proofs.Wasm.Execution.ForthFunctions.within_iff hs

/-- Every finite answer, including a fault with its final store, is computed at finite budgets. -/
theorem exec_iff (hs : StoreOk c.world.store) {reply : Answer H} :
    Effects.Exec rules (spec o mi) c reply ↔
      ∃ steps fuel, Effects.runM rules (handler o mi fuel) steps c = some (.inl reply) :=
  Proofs.Wasm.Execution.ForthFunctions.exec_iff hs

/-- At a fixed grow oracle two finite host-free executions agree on the whole reply. -/
theorem exec_unique (hs : StoreOk c.world.store) {a b : Answer H}
    (ha : Effects.Exec rules (spec o mi) c a) (hb : Effects.Exec rules (spec o mi) c b) : a = b :=
  Proofs.Wasm.Execution.ForthFunctions.exec_unique hs ha hb

end Programs

end Silmaril.Wasm.Execution.ForthFunctions
