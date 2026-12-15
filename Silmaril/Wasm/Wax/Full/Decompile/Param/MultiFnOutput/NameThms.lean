module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnOutput

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Resolving a fully named index space preserves absolute positions. -/
theorem named_range (g : Nat → String) (n : Nat) :
    Resolve.named ((List.range n).map fun i => some (g i)).toArray =
      (List.range n).map fun i => (i, g i) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnOutputP.named_range g n

end Silmaril.Wasm.Wax.Full.Decompile.Param
