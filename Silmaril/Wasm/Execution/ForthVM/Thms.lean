module

public import Silmaril.Wasm.Execution.ForthVM.Instance
public import Silmaril.Wasm.Game.Accept.Export.Defs
public import Silmaril.Wasm.Binary.Core.DecodeSound
import Silmaril.Proofs.Wasm.Execution.ForthVM.Instance

/-! # From Wasm bytes to a closed Forth interpreter instance -/

public section
namespace Silmaril.Wasm.Execution.ForthVM

theorem decode_eq : Binary.Core.decode? bytes = some ForthVM.module := Proofs.decode_eq

theorem encodes : Binary.Core.Encodes bytes.data.toList ForthVM.module :=
  Binary.Core.decode?_sound decode_eq

theorem validate_eq : Validation.validate? ForthVM.module = some moduleType := Proofs.validate_eq

theorem valid : Validation.ModuleOk ForthVM.module moduleType :=
  Validation.validate?_sound validate_eq

theorem isInstance : Game.IsInstance ForthVM.module moduleType scalar := Proofs.isInstance

/-- Instantiation at the empty store has no pending initialization or start code. -/
theorem instantiate (P : Numerics.Profile) (host : Core.HostSemantics Nat) :
    Core.Instantiate P host {} ForthVM.module [] ⟨store, ⟨[], modInst⟩, []⟩ :=
  Proofs.instantiate P host

theorem export_eq : Game.Accept.exportFunc? modInst "eval" = some 0 := rfl

end Silmaril.Wasm.Execution.ForthVM
