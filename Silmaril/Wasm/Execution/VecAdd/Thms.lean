module

public import Silmaril.Wasm.Execution.VecAdd.Defs
import Silmaril.Proofs.Wasm.Execution.VecAdd.Scalar
import Silmaril.Proofs.Wasm.Execution.VecAdd.Lanes

/-! # Nearest-even f32x4.add and f64x2.add, including signed zeros -/

public section

namespace Silmaril.Wasm.VecAdd

open Numerics Numeric.Ieee754

variable {s : FloatShape} {x y : V128}

theorem nonNaN {a b : Binary (format s)} (h : inRange s a b) :
    (Std.deliverQ (format s).fmt .afterRounding .nearestTiesToEven
      (Std.exactAdd .nearestTiesToEven a.datum b.datum)).1.isNaN = false := by
  cases s
  · exact (Proofs.Wasm.VecAdd.scalar32 a b h).2
  · exact (Proofs.Wasm.VecAdd.scalar64 a b h).2

/-- The partial canonical SIMD evaluator returns this entire word. -/
theorem canonical (h : supported s x y) :
    vbinopFloat s .add x y = some (image s x y) :=
  Proofs.Wasm.VecAdd.canonical h

/-- Membership in the profile's allowed result set for standard addition. -/
theorem admitted (P : Profile) (h : supported s x y) :
    VecFloatBinOpRel P s .add x y (image s x y) :=
  Proofs.Wasm.VecAdd.admitted P h

end Silmaril.Wasm.VecAdd
