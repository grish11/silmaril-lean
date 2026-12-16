module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Engine.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Device.View.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Device.Provider
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready

/-! # Linkage and isolation from actual Core allocation -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device.Proofs

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s t : Store H} {vm : ModuleInst}
  {n base addr : Nat} {d : State} {b : Bounds} {reg : Bool} {limit : Option Nat}
  {dev eng : ByteArray} {out : Entry.Ready H}

theorem allocated {body : Module.Bodies} {extra : Module.Extra} (live : Live n base addr s d)
    (ha : Module.Allocated s t vm (addresses base) table body extra) :
    Bindings vm base addr ∧ Live n base addr t d := by
  obtain ⟨_, hm, _⟩ := live.memory
  have keep : t.mems[addr]? = s.mems[addr]? := by
    rw [ha.mems, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).1]
  refine ⟨⟨?_, ?_, live.disjoint_fresh ha.memories⟩, Device.live_transport live ha.prefixFuncs keep⟩
  · rw [ha.functions]; exact List.prefix_append ..
  · intro j w hj
    have hp := (List.prefix_append (table.map (·.sig.defined)) _).trans
      (Module.types_prefix table body extra)
    obtain ⟨suffix, hs⟩ := hp
    have hi : j < (table.map (·.sig.defined)).length := by
      simpa using (List.getElem?_eq_some_iff.mp hj).1
    rw [ha.types, ← hs, List.getElem?_append_left hi, List.getElem?_map, hj]
    rfl

theorem prepare_iff (hd : emit n = .ok dev) (he : Module.emit b table reg limit = .ok eng) :
    Prepare P host s dev eng out ↔
      Entry.ReadyAfter P host ⟨initStore n s, Module.engine b table reg limit,
        (addresses s.funcs.length).map .func⟩ out := by
  have hn := (emit_sound hd).1
  have hr := resolveAll (Device.installed n s)
  constructor
  · rintro ⟨m, e, provider, as, hm, hv, hp, hres, out⟩
    cases Option.some.inj ((decode_emit hd).symm.trans hm)
    cases Option.some.inj ((Module.emit_decode he).symm.trans hv)
    cases (Device.ready_iff hn).mp hp
    cases Option.some.inj (hr.symm.trans hres)
    exact out
  · intro h
    exact ⟨_, _, _, _, decode_emit hd, Module.emit_decode he, Device.ready P host hn s, hr, h⟩

theorem prepare_unique (P : Profile) (host : HostSemantics H) (s : Store H)
    (hd : emit n = .ok dev) (he : Module.emit b table reg limit = .ok eng) :
    ∃! out, Prepare P host s dev eng out := by
  have build := Module.emit_build he
  obtain ⟨out, h⟩ := Module.ready_exists P host build (Words.imports_ok (resolveAll (Device.installed n s)))
  exact ⟨out, (prepare_iff hd he).mpr h, fun _ k => Module.ready_unique build ((prepare_iff hd he).mp k) h⟩

theorem prepared (hd : emit n = .ok dev) (he : Module.emit b table reg limit = .ok eng)
    (h : Prepare P host s dev eng out) :
    Module.Allocated (initStore n s) out.store out.instance_ (addresses s.funcs.length)
      table (Module.bodies b table reg) (Module.extra table.length reg limit) ∧
    Bindings out.instance_ s.funcs.length s.mems.length ∧
    Live n s.funcs.length s.mems.length out.store State.zero ∧
    (reg = true → Register.Rep out.store out.instance_ table.length false) := by
  have ready := (prepare_iff hd he).mp h
  have al := Module.ready_allocated (Module.emit_build he) ready
  obtain ⟨bindings, live⟩ := allocated (Device.initial_live (emit_sound hd).1 s) al
  refine ⟨al, bindings, live, ?_⟩
  rintro rfl
  exact Module.ready_registered (Module.emit_build he) ready

theorem growing_pair (hn : valid n) (reg : Bool) :
    ∃ dev eng, emit n = .ok dev ∧ Module.emit .growing table reg = .ok eng := by
  obtain ⟨dev, hd⟩ := emit_complete hn
  have ok : (Module.emit .growing table reg).isOk := by
    simp only [Module.emit, Module.build, Module.checkConfig, Device.table_ok]
    cases reg <;> decide +kernel
  cases he : Module.emit .growing table reg with
  | error msg => rw [he] at ok; cases ok
  | ok eng => exact ⟨dev, eng, hd, rfl⟩

theorem provider_spec (q : Call) {id : Cell} (h : q.word.index = id.toNat)
    {d' : State} {r : Machine.Reply Nat} :
    provider n d id q.args d' r ↔ d' = (step n d q).1 ∧ r = machineReply (step n d q).2 := by
  constructor
  · rintro ⟨p, _, args, st, ret⟩
    have same : p = q := by
      cases p <;> cases q <;> simp [Call.args] at args ⊢ <;> assumption
    subst p
    exact ⟨st, ret⟩
  · rintro ⟨st, ret⟩
    exact ⟨q, h, rfl, st, ret⟩

theorem provider_domain (n : Nat) (d : State) (id : Cell) (xs : List Cell) :
    (∃ d' r, provider n d id xs d' r) ↔
      ∃ w, table[id.toNat]? = some w ∧ xs.length = w.sig.inputs := by
  constructor
  · rintro ⟨_, _, q, hi, rfl, _⟩
    rw [← hi]
    exact ⟨_, Device.index_eq q.word, (Device.accepts q.word q.args).mp ⟨q, rfl, rfl⟩⟩
  · rintro ⟨_, hw, len⟩
    obtain ⟨q, hi, _, hxs⟩ := Device.index_call hw len
    exact ⟨_, _, q, hi, hxs, rfl, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Device.Proofs
