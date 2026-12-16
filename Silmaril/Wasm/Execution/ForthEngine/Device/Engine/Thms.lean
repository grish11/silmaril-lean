module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Engine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Device.View.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Device.Provider
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready

import Silmaril.Proofs.Wasm.Execution.ForthEngine.Device.Engine.Prepare

/-! # Linkage and isolation from actual Core allocation -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {vm : ModuleInst}
  {n base addr : Nat} {d : State} {b : Bounds} {reg : Bool} {limit : Option Nat}
  {dev eng : ByteArray} {out : Entry.Ready H}

/-- Loading an engine retains even a previously used device. -/
theorem allocated {body : Module.Bodies} {extra : Module.Extra} (live : Live n base addr s d)
    (ha : Module.Allocated s t vm (addresses base) table body extra) :
    Bindings vm base addr ∧ Live n base addr t d :=
  Proofs.allocated live ha

/-- Instantiating an engine does not reset a shared, possibly dirty device. -/
theorem allocated_world {body : Module.Bodies} {extra : Module.Extra} (hi : invariant n base addr s)
    (ha : Module.Allocated s t vm (addresses base) table body extra) :
    invariant n base addr t ∧ view n addr t = view n addr s := by
  have live := (allocated hi ha).2
  exact ⟨live_invariant live, view_eq live (fun _ h => view_outside s h)⟩

/-- Both name resolution and allocation have concrete witnesses. -/
theorem prepare_iff (hd : emit n = .ok dev) (he : Module.emit b table reg limit = .ok eng) :
    Prepare P host s dev eng out ↔
      Entry.ReadyAfter P host ⟨initStore n s, Module.engine b table reg limit,
        (addresses s.funcs.length).map .func⟩ out :=
  Proofs.prepare_iff hd he

/-- Every pair of successfully emitted binaries has a unique ready instance. -/
theorem prepare_unique (P : Profile) (host : HostSemantics H) (s : Store H)
    (hd : emit n = .ok dev) (he : Module.emit b table reg limit = .ok eng) :
    ∃! out, Prepare P host s dev eng out :=
  Proofs.prepare_unique P host s hd he

/-- Resources of the real linked modules. The table starts unregistered. -/
theorem prepared (hd : emit n = .ok dev) (he : Module.emit b table reg limit = .ok eng)
    (h : Prepare P host s dev eng out) :
    Module.Allocated (initStore n s) out.store out.instance_ (addresses s.funcs.length)
      table (Module.bodies b table reg) (Module.extra table.length reg limit) ∧
    Bindings out.instance_ s.funcs.length s.mems.length ∧
    Live n s.funcs.length s.mems.length out.store State.zero ∧
    (reg = true → Register.Rep out.store out.instance_ table.length false) :=
  Proofs.prepared hd he h

/-- No emission hypothesis is needed for the growing interpreter, in either mode. -/
theorem growing_pair (hn : valid n) (reg : Bool) :
    ∃ dev eng, emit n = .ok dev ∧ Module.emit .growing table reg = .ok eng :=
  Proofs.growing_pair hn reg

/-- A freshly loaded device supplies the single-command invariant and zero world. -/
theorem prepared_world (hd : emit n = .ok dev) (he : Module.emit b table reg limit = .ok eng)
    (h : Prepare P host s dev eng out) :
    invariant n s.funcs.length s.mems.length out.store ∧ view n s.mems.length out.store = State.zero := by
  have live := (prepared hd he h).2.2.1
  exact ⟨live_invariant live, view_eq live (fun _ _ => rfl)⟩

/-- The address of an import is independent of the engine's own function base. -/
theorem Bindings.lookup (bind : Bindings vm base addr) (w : Word) :
    vm.funcs[w.index]? = some (base + w.index) := by
  obtain ⟨_, h⟩ := bind.imports
  rw [← h]
  cases w <;> rfl

theorem provider_spec (q : Call) {id : Cell} (h : q.word.index = id.toNat)
    {d' : State} {r : Machine.Reply Nat} :
    provider n d id q.args d' r ↔ d' = (step n d q).1 ∧ r = machineReply (step n d q).2 :=
  Proofs.provider_spec q h

theorem provider_domain (n : Nat) (d : State) (id : Cell) (xs : List Cell) :
    (∃ d' r, provider n d id xs d' r) ↔
      ∃ w, table[id.toNat]? = some w ∧ xs.length = w.sig.inputs :=
  Proofs.provider_domain n d id xs

end Silmaril.Wasm.Execution.ForthEngine.Device
