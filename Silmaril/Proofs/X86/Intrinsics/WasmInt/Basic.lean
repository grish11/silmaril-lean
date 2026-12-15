module

public import Silmaril.X86.Intrinsics.WasmInt.Defs
public import Silmaril.X86.Intrinsics.Words.Thms
public import Silmaril.X86.Features.Ext.SsePacked.Semantics
public import Silmaril.Wasm.Execution.VecInt.Thms

namespace Silmaril.Proofs.X86.Intrinsics.WasmInt

open Silmaril.Wasm Numerics VecInt
open Silmaril.X86.Datatype Silmaril.X86.Intrinsics Silmaril.X86.Features.SsePacked
open Silmaril.Numeric (Vec)

public theorem arith_eq {s : WordSize} (p : Words 128 s) (op : Words.Op) (x y : V128) :
    p.arith op x y = pack (Vec.zipWith (op.eval s) (input s.bits x) (input s.bits y)) := by
  apply p.lanes.ext
  intro i
  rw [p.get_arith]
  simp only [p.lanes.get_eq_extract]
  exact (input_pack (Vec.zipWith (op.eval s) (input s.bits x) (input s.bits y)) i).symm

/-- The SSE fold over absolute bit offsets is the Wasm lane join shifted by
the starting offset. Generalize the start to peel off the low lane. -/
private theorem fold_eq_join (w : Nat) (f : Nat → BitVec w) (n k : Nat) :
    (List.range' k n).foldr (fun i acc => acc + (f i).toNat % 2 ^ w * 2 ^ (i * w)) 0 =
      joinNat w (List.ofFn fun i : Fin n => f (k + i.val)) * 2 ^ (k * w) := by
  induction n generalizing k with
  | zero => simp [joinNat]
  | succ n ih =>
    rw [List.range'_succ, List.foldr_cons, ih, List.ofFn_succ, joinNat,
      Nat.mod_eq_of_lt (f k).isLt, Nat.succ_mul, Nat.pow_add]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_mul]
    ac_rfl

public theorem map2_eq (w : Nat) (f : BitVec w → BitVec w → BitVec w) (x y : V128) :
    map2 w f x y = pack (Vec.zipWith f (input w x) (input w y)) := by
  unfold map2 ofLanes
  rw [List.range_eq_range', fold_eq_join]
  simp only [Nat.zero_add, Nat.zero_mul, Nat.pow_zero, Nat.mul_one]
  rfl

private theorem ssat_eq (w : Nat) (z : Int) :
    ssat w z = BitVec.ofInt w (VecLane.satS w z) := by
  have hp : (0 : Int) < 2 ^ (w - 1) := Int.pow_pos (by decide)
  unfold ssat VecLane.satS
  split
  · congr 1; omega
  · split <;> congr 1 <;> omega

private theorem usat_eq (w : Nat) (z : Int) :
    usat w z = BitVec.ofInt w (VecLane.satU w z) := by
  have hp : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  unfold usat VecLane.satU
  split
  · rw [show max 0 (min z (2 ^ w - 1)) = 0 by omega]
    rfl
  · split
    · rw [show max 0 (min z (2 ^ w - 1)) = 2 ^ w - 1 by omega,
        show (2 ^ w - 1 : Int) = ↑(2 ^ w - 1 : Nat) by
          rw [Int.ofNat_sub (Nat.two_pow_pos w), Int.natCast_pow]; rfl,
        BitVec.ofInt_natCast]
      rw [← BitVec.toNat_allOnes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [show max 0 (min z (2 ^ w - 1)) = z by omega, ← BitVec.ofInt_natCast,
        Int.toNat_of_nonneg (by omega)]

private theorem clamp_signed (s : WordSize) (z : Int) :
    Words.clamp s .signed z = BitVec.ofInt s.bits (VecLane.satS s.bits z) := by
  unfold VecLane.satS
  rw [min_comm z]
  rfl

private theorem clamp_unsigned (s : WordSize) (z : Int) :
    Words.clamp s .unsigned z = BitVec.ofInt s.bits (VecLane.satU s.bits z) := by
  unfold VecLane.satU
  rw [min_comm z]
  rfl

variable {sh : IntShape} {op : VecIntBinOp} {s : WordSize} {a : Words.Op} {instr : PIntOp}

public theorem canonical (h : WasmInt.Match sh op s a instr) (p : Words 128 s) (x y : V128) :
    vbinopInt sh op x y = some (p.arith a x y) := by
  rw [arith_eq]
  cases h <;> simp only [vbinopInt, ivbinop_eq]
  all_goals
    apply congrArg some
    apply congrArg pack
    funext i
    simp only [Vec.zipWith, Words.Op.eval, clamp_signed, clamp_unsigned]
    rfl

public theorem canonical_sse (h : WasmInt.Match sh op s a instr) (x y : V128) :
    vbinopInt sh op x y = some (instr.eval x y) := by
  cases h <;> simp only [vbinopInt, ivbinop_eq, PIntOp.eval, map2_eq, ssat_eq, usat_eq] <;> rfl

end Silmaril.Proofs.X86.Intrinsics.WasmInt
