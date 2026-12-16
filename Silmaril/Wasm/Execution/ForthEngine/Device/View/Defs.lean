module

public import Silmaril.Wasm.Execution.ForthEngine.Device.Model

/-! # The provider's abstract state in the current Core store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Device

variable {H : Type}

/-- The first `n` cells, extended by zero outside the logical capacity.
The missing-memory and failed-load defaults are unreachable on that interval
under `invariant`. Calls outside the interval still trap. -/
def view (n addr : Nat) (s : Core.Store H) : State := fun i =>
  if i.toNat < n then
    match s.mems[addr]? with
    | none => 0
    | some mi => (Execution.Memory.load mi.bytes (i.toNat * 4) 4).getD 0
  else 0

/-- Read the model state from the current store, without a separate state parameter. -/
def invariant (n base addr : Nat) (s : Core.Store H) : Prop :=
  Live n base addr s (view n addr s)

end Silmaril.Wasm.Execution.ForthEngine.Device
