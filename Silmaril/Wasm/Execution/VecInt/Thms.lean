module

public import Silmaril.Wasm.Execution.VecInt.Defs
public import Silmaril.Numeric.Vec.Word.Thms
import Silmaril.Proofs.Wasm.Execution.VecInt.Basic

/-! # Lane-local integer operations through portable Vec -/

public section

namespace Silmaril.Wasm.VecInt

open Numerics Numeric

@[devectorize] theorem input_pack {w : Nat} (v : Vec (BitVec w) (128 / w)) (i : Fin (128 / w)) :
    input w (pack v) i = v i :=
  Proofs.Wasm.VecInt.input_pack v i

/-- Any binary operation at one integer shape uses the same two lane indices. -/
theorem ivbinop_eq (s : IntShape) (f : ILane s → ILane s → ILane s) (x y : V128) :
    ivbinop s f x y =
      pack (Vec.zipWith f (input s.laneWidth x) (input s.laneWidth y)) :=
  Proofs.Wasm.VecInt.ivbinop_eq s f x y

theorem add (s : IntShape) (x y : V128) :
    vbinopInt s .add x y =
      some (pack (Vec.Word.add (input s.laneWidth x) (input s.laneWidth y))) :=
  congrArg some (ivbinop_eq s (· + ·) x y)

theorem sub (s : IntShape) (x y : V128) :
    vbinopInt s .sub x y =
      some (pack (Vec.Word.sub (input s.laneWidth x) (input s.laneWidth y))) :=
  congrArg some (ivbinop_eq s (· - ·) x y)

end Silmaril.Wasm.VecInt
