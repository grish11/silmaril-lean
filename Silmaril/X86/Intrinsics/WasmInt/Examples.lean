module

import Silmaril.X86.Intrinsics.WasmInt.Thms

open Silmaril.Wasm Numerics Silmaril.X86.Intrinsics
open Silmaril.X86.Features.SsePacked (PIntOp)
open WasmInt (Match)

-- Lane 0 is 255 + 1, lane 1 is 127 + 1, lane 15 is 17 + 34.
-- The wrapped carry from lane 0 never reaches lane 1.
private def x : V128 := 0x11000000000000000000000000007fff
private def y : V128 := 0x22000000000000000000000000000101

private theorem byteAdd :
    vbinopInt .i8x16 .add x y = some 0x33000000000000000000000000008000 ∧
    vbinopInt .i8x16 (.addSat .signed) x y = some 0x33000000000000000000000000007f00 ∧
    vbinopInt .i8x16 (.addSat .unsigned) x y = some 0x330000000000000000000000000080ff := by
  decide +kernel

-- 0 - 1 in lane 0 and -32768 - 1 in lane 1 exercise both lower clamps.
private theorem wordSub :
    PIntOp.psubw.eval 0x80000000 0x00010001 = 0x7fffffff ∧
    PIntOp.psubsw.eval 0x80000000 0x00010001 = 0x8000ffff ∧
    PIntOp.psubusw.eval 0x80000000 0x00010001 = 0x7fff0000 := by
  decide +kernel

-- The high qword stays 5 when the low qword borrows.
private theorem qwordSub :
    (Words.ofWidth .xmm .qword).arith .sub 0x50000000000000000 1 =
      0x5ffffffffffffffff := by decide +kernel

-- No per-input hypotheses, including for a profile with relaxed SIMD enabled.
example (P : Profile) (a b : V128) :
    vecIntBinOp P .i16x8 (.subSat .unsigned) a b = PIntOp.psubusw.eval a b :=
  Match.psubusw.profile P a b

example (a b : V128) :
    vbinopInt .i64x2 .sub a b = some ((Words.ofWidth .xmm .qword).arith .sub a b) :=
  Match.psubq.canonical _ a b

-- Project an arbitrary dword of the named operation through portable Word.add.
example (a b : V128) (i : Fin 4) :
    VecInt.input 32 (PIntOp.paddd.eval a b) i = VecInt.input 32 a i + VecInt.input 32 b i := by
  have e := Option.some.inj ((Match.paddd.canonical_sse a b).symm.trans (VecInt.add .i32x4 a b))
  rw [e]
  simp only [IntShape.laneWidth, devectorize]

-- A raw count equal to the lane width separates the ordinary shift contracts.
private theorem shiftCount :
    vshiftop .i32x4 .shl 1 32 = 1 ∧
    (Words.ofWidth .xmm .dword).shift .left (.imm 32) 1 = 0 := by decide +kernel
