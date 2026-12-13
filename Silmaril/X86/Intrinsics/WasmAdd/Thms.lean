module

public import Silmaril.X86.Intrinsics.VecBridge.Thms
public import Silmaril.Wasm.Execution.VecAdd.Thms
import Silmaril.Proofs.X86.Intrinsics.WasmAdd.Basic

/-! # Standard Wasm SIMD addition and all-active packed XMM addition -/

public section

namespace Silmaril.X86.Intrinsics.WasmAdd

open Wasm Wasm.Numerics

variable {s : FloatShape} (p : FP 128 (VecAdd.format s)) {x y : V128}

/-- Compare the complete destination word, discarding x86 flags. -/
theorem value_eq (h : VecAdd.supported s x y) :
    (p.arith .add (.supplied .nearestTiesToEven) x y).value = VecAdd.image s x y :=
  Proofs.X86.Intrinsics.WasmAdd.value_eq p h

theorem canonical (h : VecAdd.supported s x y) :
    vbinopFloat s .add x y = some (p.arith .add (.supplied .nearestTiesToEven) x y).value := by
  rw [value_eq p h]
  exact VecAdd.canonical h

theorem admitted (P : Profile) (h : VecAdd.supported s x y) :
    VecFloatBinOpRel P s .add x y (p.arith .add (.supplied .nearestTiesToEven) x y).value := by
  rw [value_eq p h]
  exact VecAdd.admitted P h

end Silmaril.X86.Intrinsics.WasmAdd
