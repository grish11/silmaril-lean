module

public import Silmaril.Wasm.Execution.ForthVM.Instance
public import Silmaril.Wasm.Game.Accept.Export.Defs
public import Silmaril.Wasm.Binary.Core.DecodeSound
import Silmaril.Proofs.Wasm.Execution.ForthVM.Instance
import Silmaril.Proofs.Wasm.Execution.ForthVM.Dispatch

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

/-! ## Composable entry and worker bodies -/

section Linked

open Core Numerics

variable {H : Type} {P : Profile} {host : HostSemantics H} {s s' : Store H}
  {f f' : Frame} {c : Cell} {st : Stack} {idx : FuncIdx} {ext : Expr}

/-- Reduce the fixed dispatch prefix in any module with the four worker
parameters in the first locals. The selected continuation may change the
store and frame, return values, trap or throw. -/
theorem dispatch_steps {r : Result} (hf : f.locals.take 4 = (args c st).map some)
    (h : Steps P host ⟨s, f, resume idx ext c (action c st)⟩ ⟨s', f', r.toAdmin⟩) :
    Steps P host ⟨s, f, expression (dispatchCode idx ext)⟩ ⟨s', f', r.toAdmin⟩ :=
  Proofs.dispatch_steps hf h

/-- The first two locals of the entry frame seed a singleton data stack. -/
theorem entry_steps {x : Cell} {dest : Config H}
    (hf : f.locals.take 2 = [some (.i32 c), some (.i32 x)])
    (h : Steps P host ⟨s, f, vals (args c (.one x)) ++ [.plain (.call idx)]⟩ dest) :
    Steps P host ⟨s, f, expression (entryBody idx)⟩ dest :=
  Proofs.entry_steps hf h

end Linked

end Silmaril.Wasm.Execution.ForthVM
