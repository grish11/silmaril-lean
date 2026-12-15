module

import Silmaril.X86.Intrinsics.WasmAdd.Thms

open Silmaril.Wasm Numerics Silmaril.X86.Intrinsics

-- From low to high the lanes test a midpoint, cancellation, two negative zeros and two subnormals.
private def x : V128 := 0x0000000180000000bf8000003f800000
private def y : V128 := 0x00000001800000003f80000033800000

example : vbinopFloat .f32x4 .add x y =
    some 0x0000000280000000000000003f800000 := by decide +kernel

example : vbinopFloat .f32x4 .add x y =
    some ((FP.ps .xmm).arith .add (.supplied .nearestTiesToEven) x y).value := by
  apply WasmAdd.canonical (s := .f32x4)
  unfold VecAdd.supported VecAdd.inRange
  decide +kernel

-- In binary64 the tie above 1 rounds down. The high lane rounds an odd tie up.
example : vbinopFloat .f64x2 .add 0x3ff00000000000013ff0000000000000
    0x3ca00000000000003ca0000000000000 = some 0x3ff00000000000023ff0000000000000 := by
  decide +kernel

-- The same result is admitted in every profile, including the specification profile.
example (P : Profile) (v w : V128) (h : VecAdd.supported .f64x2 v w) :
    VecFloatBinOpRel P .f64x2 .add v w
      ((FP.pd .xmm).arith .add (.supplied .nearestTiesToEven) v w).value :=
  WasmAdd.admitted (s := .f64x2) (FP.pd .xmm) P h

-- A noncanonical quiet NaN survives in the x86 profile. Canonical Wasm drops its payload.
example : vbinopFloat .f64x2 .add 0x7ff8000000000001 0 = some 0x7ff8000000000000 ∧
    ((FP.pd .xmm).arith .add (.supplied .nearestTiesToEven) 0x7ff8000000000001 0).value =
      0x7ff8000000000001 := by decide +kernel

-- The specification profile admits this payload.
example : VecFloatBinOpRel .spec .f64x2 .add 0x7ff8000000000001 0 0x7ff8000000000001 := by
  refine ⟨[0x7ff8000000000001#64, 0#64], ?_, rfl⟩
  refine .cons ?_ (.cons ?_ .nil)
  · exact (by decide +kernel : floatBinOpRel .f64 .add 0x7ff8000000000001 0 0x7ff8000000000001)
  · exact floatBinOpRel_self .f64 .add 0 0
