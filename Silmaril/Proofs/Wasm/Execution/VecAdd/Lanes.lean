module

public import Silmaril.Wasm.Execution.VecAdd.Defs
import Silmaril.Proofs.Wasm.Execution.VecAdd.Scalar

namespace Silmaril.Proofs.Wasm.VecAdd

open Silmaril.Wasm Numerics Silmaril.Wasm.VecAdd Silmaril.Numeric.Ieee754

private theorem zip_lanes (w n : Nat) (x y : V128) (f : BitVec w → BitVec w → BitVec w)
    (v : Fin n → BitVec w)
    (h : ∀ i, f (x.extractLsb' (i.val * w) w) (y.extractLsb' (i.val * w) w) = v i) :
    List.zipWith f (lanesW w n x) (lanesW w n y) = List.ofFn v := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hi' : i < n := by simpa using hi
  rw [List.getElem_zipWith, List.getElem_ofFn, getElem_lanesW _ _ _ _ hi',
    getElem_lanesW _ _ _ _ hi', Nat.mul_comm w i]
  exact h ⟨i, hi'⟩

public theorem canonical {s : FloatShape} {x y : V128} (h : supported s x y) :
    vbinopFloat s .add x y = some (image s x y) := by
  cases s
  · exact congrArg (fun ls => some (invLanesW 32 ls))
      (zip_lanes 32 4 x y (floatBinOp .f32 .add) _ fun i =>
        (congrArg Binary.bits (scalar32 _ _ (h i)).1).symm)
  · exact congrArg (fun ls => some (invLanesW 64 ls))
      (zip_lanes 64 2 x y (floatBinOp .f64 .add) _ fun i =>
        (congrArg Binary.bits (scalar64 _ _ (h i)).1).symm)

public theorem admitted (P : Profile) {s : FloatShape} {x y : V128} (h : supported s x y) :
    VecFloatBinOpRel P s .add x y (image s x y) := by
  unfold VecFloatBinOpRel
  cases P.nan with
  | spec => exact vbinopFloatRel_self _ _ _ _ _ (canonical h)
  | canonical => exact canonical h

end Silmaril.Proofs.Wasm.VecAdd
