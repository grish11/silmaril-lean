module

public import Silmaril.Wasm.Execution.ForthVM.Instance
public import Silmaril.Wasm.Binary.Core.DecodeSound
import Silmaril.Wasm.Verify.Kernel.Defs

public section
namespace Silmaril.Wasm.Execution.ForthVM.Proofs

open Validation

set_option maxRecDepth 18000 in
theorem decode_eq : Binary.Core.decode? bytes = some ForthVM.module := by kernel_rfl

set_option maxRecDepth 18000 in
theorem validate_eq : validate? ForthVM.module = some moduleType := by kernel_rfl

theorem isInstance : Game.IsInstance ForthVM.module moduleType scalar := by
  refine ⟨validate_eq, by simp [moduleType], .nil, ?_, ?_⟩
  · exact ⟨⟨[], modInst⟩, rfl, rfl⟩
  · exact .cons ⟨⟨defined entryType, modInst, .wasm entry⟩, rfl, rfl⟩ .nil

theorem instantiate (P : Numerics.Profile) (host : Core.HostSemantics Nat) :
    Core.Instantiate P host {} ForthVM.module [] ⟨store, ⟨[], modInst⟩, []⟩ := by
  apply Core.instantiate?_sound (ev := fun _ _ _ => none)
  · intro _ _ _ _ _ h
    cases h
  · rfl
  · exact ⟨_, [], validate?_sound validate_eq, .nil⟩

end Silmaril.Wasm.Execution.ForthVM.Proofs
