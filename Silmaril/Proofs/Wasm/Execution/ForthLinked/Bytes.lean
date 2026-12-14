module

public import Silmaril.Wasm.Execution.ForthLinked.Bytes
public import Silmaril.Wasm.Binary.Core.Decode
import Silmaril.Wasm.Verify.Kernel.Defs

/-! Connect the static binaries to the Core AST. -/

public section
namespace Silmaril.Proofs.Wasm.Execution.ForthLinked

open Silmaril.Wasm Silmaril.Wasm.Execution.ForthLinked

theorem decode_eq : Binary.Core.decode? bytes = some module := by kernel_rfl

theorem example_decode_eq (e : Example) : Binary.Core.decode? e.bytes = some e.module := by
  cases e <;> kernel_rfl

end Silmaril.Proofs.Wasm.Execution.ForthLinked
