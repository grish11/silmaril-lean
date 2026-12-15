module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Many.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncExports

/-- Export every defined function under its own name, in index order. -/
def ordered {α : Type} (fs : List (String × α)) : List Wasm.Export :=
  fs.zipIdx.map fun (p, i) => ⟨p.1, .func (fidx i)⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncExports
