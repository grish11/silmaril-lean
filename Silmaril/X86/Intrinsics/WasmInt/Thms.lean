module

public import Silmaril.X86.Intrinsics.WasmInt.Defs
public import Silmaril.X86.Intrinsics.Words.Thms
public import Silmaril.X86.Features.Ext.SsePacked.Semantics
public import Silmaril.Wasm.Execution.VecInt.Thms
public import Silmaril.Wasm.Numerics.VectorProfile
import Silmaril.Proofs.X86.Intrinsics.WasmInt.Basic

/-! # Exact packed integer results on all inputs -/

public section

namespace Silmaril.X86.Intrinsics.WasmInt

open Wasm Numerics VecInt Datatype Features.SsePacked
open Numeric (Vec)

/-- The all-active intrinsic applies its scalar operation independently at each index. -/
theorem arith_eq {s : WordSize} (p : Words 128 s) (op : Words.Op) (x y : V128) :
    p.arith op x y = pack (Vec.zipWith (op.eval s) (input s.bits x) (input s.bits y)) :=
  Proofs.X86.Intrinsics.WasmInt.arith_eq p op x y

theorem map2_eq (w : Nat) (f : BitVec w → BitVec w → BitVec w) (x y : V128) :
    map2 w f x y = pack (Vec.zipWith f (input w x) (input w y)) :=
  Proofs.X86.Intrinsics.WasmInt.map2_eq w f x y

namespace Match

variable {sh : IntShape} {op : VecIntBinOp} {s : WordSize} {a : Words.Op} {instr : PIntOp}
  (h : Match sh op s a instr)

include h

theorem valid : op.valid sh = true := by cases h <;> rfl

/-- Canonical Wasm evaluation always succeeds with the unmasked XMM intrinsic result. -/
theorem canonical (p : Words 128 s) (x y : V128) :
    vbinopInt sh op x y = some (p.arith a x y) :=
  Proofs.X86.Intrinsics.WasmInt.canonical h p x y

/-- Compare the named SSE operation on the same two register values. -/
theorem canonical_sse (x y : V128) :
    vbinopInt sh op x y = some (instr.eval x y) :=
  Proofs.X86.Intrinsics.WasmInt.canonical_sse h x y

theorem intrinsic_eq_sse (p : Words 128 s) (x y : V128) :
    p.arith a x y = instr.eval x y :=
  Option.some.inj ((h.canonical p x y).symm.trans (h.canonical_sse x y))

/-- All execution profiles take the standard branch for these operations. -/
theorem profile (P : Profile) (x y : V128) :
    vecIntBinOp P sh op x y = instr.eval x y := by
  have e : vecIntBinOp P sh op x y = (vbinopInt sh op x y).getD 0 := by cases h <;> rfl
  rw [e, h.canonical_sse x y]
  rfl

end Match
end Silmaril.X86.Intrinsics.WasmInt
