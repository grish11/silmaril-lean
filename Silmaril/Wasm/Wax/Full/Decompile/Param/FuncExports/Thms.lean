module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FuncExports.Defs
public import Silmaril.Wasm.Validation.Check.ValidateFinal
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFuncExports
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports.Indices

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FuncExports

open Wasm.Validation

variable {α : Type} (fs : List (String × α))

theorem exact_iff : (∀ i < fs.length, (fidx i).toNat = i) ↔ fs.length ≤ 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports.exact_iff fs

theorem names : (ordered fs).map Wasm.Export.name = fs.map Prod.fst :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports.names_expOf fs

theorem checked (C : Context) (hf : C.funcs.length = fs.length) (hl : fs.length ≤ 2 ^ 32) :
    ((ordered fs).mapM (defaultCheckers.export? C)).isSome :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports.checked fs C hf hl

theorem lowered (m : Wasm.Module) (hi : m.imports = []) (hg : m.globals = []) (hm : m.memories = [])
    (hf : m.funcs.length = fs.length) (he : m.exports = ordered fs) (hl : fs.length ≤ 2 ^ 32) :
    Convert.loweredExports m 0 0 = m.exports :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports.lowered fs m hi hg hm hf he hl

theorem attrs (m : Wasm.Module) (he : m.exports = ordered fs) (hl : fs.length ≤ 2 ^ 32)
    (p : String × α) (i : Nat) (h : (p, i) ∈ fs.zipIdx) :
    Convert.exportAttrs m (.func (fidx i)) = [Convert.stringAttr "export" p.1] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FuncExports.attrs fs m he hl p i h

end Silmaril.Wasm.Wax.Full.Decompile.Param.FuncExports
