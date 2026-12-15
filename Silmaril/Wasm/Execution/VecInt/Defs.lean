module

public import Silmaril.Wasm.Numerics.Vector
public import Silmaril.Numeric.Vec.Word.Defs

/-! # Portable integer lanes of a Wasm v128 -/

@[expose] public section

namespace Silmaril.Wasm.VecInt

open Numerics Numeric

/-- Read complete lanes, starting at the least significant bit. -/
def input (w : Nat) (x : V128) : Vec (BitVec w) (128 / w) :=
  fun i => x.extractLsb' (i.val * w) w

/-- Use Wasm's lane join in increasing index order. -/
def pack {w : Nat} (v : Vec (BitVec w) (128 / w)) : V128 :=
  invLanesW w (List.ofFn v)

end Silmaril.Wasm.VecInt
