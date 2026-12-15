module

public import Silmaril.Wasm.Numerics.VectorProfile
public import Silmaril.Numeric.Vec.IEEE.Defs
public import Silmaril.Numeric.Ieee754.ArithmeticCorrectness

/-! # Standard Wasm SIMD addition on portable IEEE lanes -/

@[expose] public section

namespace Silmaril.Wasm.VecAdd

open Numerics Numeric Numeric.Ieee754

def format : FloatShape → Std.Interchange
  | .f32x4 => .binary32
  | .f64x2 => .binary64

abbrev width (s : FloatShape) := (format s).w + (format s).t + 1

/-- Lane zero occupies the least significant bits. -/
def input (s : FloatShape) (x : V128) : Vec (Binary (format s)) (128 / width s) :=
  fun i => ⟨x.extractLsb' (i.val * width s) (width s)⟩

/-- Observe only the result bits. Wasm has no lane flags. -/
def image (s : FloatShape) (x y : V128) : V128 :=
  let r := Vec.IEEE.add .nearestTiesToEven (input s x) (input s y)
  invLanesW (width s) (List.ofFn fun i => (r i).value.bits)

/-- Finite operands and a rounded exponent that fits in the destination. -/
def inRange : (s : FloatShape) → Binary (format s) → Binary (format s) → Prop
  | .f32x4, x, y =>
    let a := Binary32.equivF32 x
    let b := Binary32.equivF32 y
    a.toRat?.isSome ∧ b.toRat?.isSome ∧ F32.AddNoOverflow a b
  | .f64x2, x, y =>
    let a := Binary64.equivF64 x
    let b := Binary64.equivF64 y
    a.toRat?.isSome ∧ b.toRat?.isSome ∧ F64.AddNoOverflow a b

def supported (s : FloatShape) (x y : V128) : Prop :=
  ∀ i, inRange s (input s x i) (input s y i)

end Silmaril.Wasm.VecAdd
