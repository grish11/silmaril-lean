module

public import Silmaril.Wasm.Execution.VecInt.Defs

namespace Silmaril.Proofs.Wasm.VecInt

open Silmaril.Wasm Numerics Silmaril.Wasm.VecInt Silmaril.Numeric

public theorem input_pack {w : Nat} (v : Vec (BitVec w) (128 / w)) (i : Fin (128 / w)) :
    input w (pack v) i = v i := by
  unfold input pack
  rw [Nat.mul_comm i.val, ← getElem_lanesW _ _ _ _ i.isLt]
  simp only [lanesW_invLanesW (Nat.mul_div_le 128 w) _ List.length_ofFn, List.getElem_ofFn]

public theorem ivbinop_eq (s : IntShape) (f : ILane s → ILane s → ILane s) (x y : V128) :
    ivbinop s f x y =
      pack (Vec.zipWith f (input s.laneWidth x) (input s.laneWidth y)) := by
  have hn : s.lanes = 128 / s.laneWidth := by cases s <;> rfl
  unfold ivbinop IntShape.invLanes IntShape.lanesOf pack
  rw [hn]
  apply congrArg (invLanesW s.laneWidth)
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hi' : i < 128 / s.laneWidth := by simpa using hi
  rw [List.getElem_zipWith, List.getElem_ofFn, getElem_lanesW _ _ _ _ hi',
    getElem_lanesW _ _ _ _ hi', Nat.mul_comm s.laneWidth i]
  rfl

end Silmaril.Proofs.Wasm.VecInt
