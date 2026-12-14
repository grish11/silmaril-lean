module

public import Silmaril.Wasm.Execution.ForthLinked.Bytes
public import Silmaril.Wasm.Execution.ForthLinked.Spec
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.Binary.Core.DecodeSound
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Bytes
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Link
import Silmaril.Proofs.Wasm.Execution.ForthLinked.Invoke

/-! # Linking the packed Forth interpreter to a supplied Wasm module -/

public section
namespace Silmaril.Wasm.Execution.ForthLinked

open Core Numerics Validation

variable {H : Type} {s : Store H} {a : Nat} {fi : FuncInst H}

theorem decode_eq : Binary.Core.decode? bytes = some module :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.decode_eq

theorem encodes : Binary.Core.Encodes bytes.data.toList module :=
  Binary.Core.decode?_sound decode_eq

theorem valid : ModuleOk module moduleType :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.valid

/-- No start or initialization remains to run. The import can be at any valid address. -/
theorem instantiate (P : Profile) (host : HostSemantics H)
    (ha : ExternAddrOk s (.func a) (.func wordType)) :
    Instantiate P host s module [.func a]
      ⟨linked s a, {module := modInst a s.funcs.length}, []⟩ :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.instantiate P host ha

theorem export_eq (a b : Nat) : Game.Accept.exportFunc? (modInst a b) "eval" = some b := rfl

/-- In particular, the imported function still executes in its own module. -/
theorem preserved {i : Nat} (a : Nat) (hf : s.funcs[i]? = some fi) :
    (linked s a).funcs[i]? = some fi :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.preserved a hf

theorem installed (hf : s.funcs[a]? = some fi) : Installed (linked s a) a s.funcs.length :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.installed hf

theorem example_decode_eq (e : Example) : Binary.Core.decode? e.bytes = some e.module :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.example_decode_eq e

theorem example_valid (e : Example) : ModuleOk e.module exampleType :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.example_valid e

theorem example_instantiate (P : Profile) (host : HostSemantics H) (e : Example) :
    Instantiate P host {} e.module [] ⟨e.store H, {module := exampleInst}, []⟩ :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.example_instantiate P host e

theorem example_export_eq : Game.Accept.exportFunc? exampleInst "word" = some 0 := rfl

theorem example_import_ok (e : Example) (H : Type) :
    ExternAddrOk (e.store H) (.func 0) (.func wordType) :=
  .func (fi := ⟨wordType, exampleInst, .wasm e.func⟩) rfl

open ForthVM (Cell)

variable {P : Profile} {host : HostSemantics H} {b : Nat} {code input : Cell}
  {t : Store H} {r : Result}

theorem invoke_ok (hi : Installed s a b) (code input : Cell) :
    InvokeOk s b [.i32 code, .i32 input] :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.invoke_ok hi code input

/-- Every finite open-machine run is a run of the exported Core function.
The final store is shared, including on a trap or an exception. -/
theorem invoke_steps (keep : KeepsFunctions host) (hi : Installed s a b)
    (run : Runs P host a s code (.one input) t r) :
    Steps P host (invoke s b [.i32 code, .i32 input]) ⟨t, {}, r.toAdmin⟩ :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.invoke_steps keep hi run

/-- The installed code can be reused even after a stateful or trapping call. -/
theorem installed_after {c c' : Config H} (keep : KeepsFunctions host)
    (hi : Installed c.store a b) (run : Steps P host c c') : Installed c'.store a b :=
  Silmaril.Proofs.Wasm.Execution.ForthLinked.installed_of_prefix hi
    (Silmaril.Proofs.Wasm.Execution.ForthLinked.steps_prefix keep run)

end Silmaril.Wasm.Execution.ForthLinked
