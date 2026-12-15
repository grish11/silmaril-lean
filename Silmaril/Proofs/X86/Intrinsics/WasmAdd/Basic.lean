module

public import Silmaril.X86.Intrinsics.VecBridge.Thms
public import Silmaril.Wasm.Execution.VecAdd.Thms

namespace Silmaril.Proofs.X86.Intrinsics.WasmAdd

open Silmaril.X86.Intrinsics Silmaril.X86.Datatype
open Silmaril.Wasm Numerics Silmaril.Numeric.Ieee754

private theorem pack_eq_invLanes {w : Nat} (p : Packed 128 w) (v : p.Index → BitVec w) :
    p.pack v = invLanesW w (List.ofFn v) := by
  have hw : w * (128 / w) = 128 := (Nat.mul_comm ..).trans p.width_eq
  apply lanesW_injective hw
  rw [lanesW_invLanesW hw.le _ List.length_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < 128 / w := by simpa using hi
  rw [getElem_lanesW _ _ _ _ hi', Nat.mul_comm w i, List.getElem_ofFn,
    ← p.get_eq_extract _ ⟨i, hi'⟩, p.get_pack]

variable {s : FloatShape} (p : FP 128 (VecAdd.format s)) {x y : V128}

private theorem read_eq (v : V128) : p.read v = VecAdd.input s v := by
  funext i
  exact congrArg Binary.mk (p.lanes.get_eq_extract v i)

public theorem value_eq (h : VecAdd.supported s x y) :
    (p.arith .add (.supplied .nearestTiesToEven) x y).value = VecAdd.image s x y := by
  have ok : ∀ i, VecBridge.nonNaN .add .nearestTiesToEven (p.read x i) (p.read y i) := by
    rw [read_eq, read_eq]
    exact fun i => VecAdd.nonNaN (h i)
  rw [VecBridge.arith_portable p .packed x y x .all .add (.supplied .nearestTiesToEven)
    (fun i _ _ => ok i), read_eq, read_eq]
  exact pack_eq_invLanes p.lanes _

end Silmaril.Proofs.X86.Intrinsics.WasmAdd
