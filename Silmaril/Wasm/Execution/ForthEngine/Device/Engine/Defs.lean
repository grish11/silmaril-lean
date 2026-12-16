module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Instance.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Words.Link
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.Binary.Core.Decode

/-! # Loading a stateful provider and a resident Forth engine -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

open Core Numerics

/-- The function imports and types in the engine instance are immutable.
The device memory is private. -/
structure Bindings (vm : ModuleInst) (base addr : Nat) : Prop where
  imports : addresses base <+: vm.funcs
  types (j : Nat) (w : Words.Descriptor) : table[j]? = some w → vm.types[j]? = some w.sig.defined
  disjoint : addr ∉ vm.mems

/-- Decode both binaries. Instantiate the device first, resolve the two
named exports using their types, and supply their addresses to Core. -/
def Prepare {H : Type} (P : Profile) (host : HostSemantics H) (s : Store H)
    (device engine : ByteArray) (out : Entry.Ready H) : Prop :=
  ∃ m e provider addrs, Binary.Core.decode? device = some m ∧ Binary.Core.decode? engine = some e ∧
    Entry.ReadyAfter P host ⟨s, m, []⟩ provider ∧
    Words.resolveAll? provider.store
      (fun name => if name = "device" then some provider.instance_ else none) table = some addrs ∧
    Entry.ReadyAfter P host ⟨provider.store, e, addrs.map .func⟩ out

end Silmaril.Wasm.Execution.ForthEngine.Device
