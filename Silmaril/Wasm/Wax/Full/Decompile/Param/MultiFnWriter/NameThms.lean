module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.MultiFnFrame.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnWriter.NameSize
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriter

open Binary.MultiFnFrame

theorem empty_direct : NameMapOk [] := Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter.nameMapOk_nil

theorem empty_indirect : IndirectMapOk [] := Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter.indirectOk_nil

/-- The encoded size of a consecutive name map bounds all its indices and strings. -/
theorem direct (g : Nat → String) (n : Nat) (tag : UInt8)
    (h : (nameSubBytes tag ((List.range n).map fun k => (k, g k))).length < 2 ^ 32) :
    NameMapOk ((List.range n).map fun k => (k, g k)) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter.direct g n tag h

/-- The same size argument inside the name map for function zero. -/
theorem indirect (g : Nat → String) (n : Nat) (tag : UInt8)
    (h : (indirectSubBytes tag [(0, (List.range n).map fun k => (k, g k))]).length < 2 ^ 32) :
    IndirectMapOk [(0, (List.range n).map fun k => (k, g k))] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnWriter.indirect g n tag h

end Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnWriter
