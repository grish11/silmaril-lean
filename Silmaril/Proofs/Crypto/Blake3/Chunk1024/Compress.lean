module

public import Silmaril.Crypto.Blake3.Chunk1024.Defs
public import Silmaril.Proofs.Crypto.Blake3.Wide.Leaves
import Mathlib.Tactic

/-! # `compress1024` is `Swar.chunkOutputNat … 1024`

`round_eq` and `step_eq`: the inlined round is definitionally `Wide.round (width 1)`, so one
`step` is one `compress32` (`Wide.stepW_eq` at width 1). `chain_eq` follows the sixteen blocks of
the specification chain `chainCV`; `rootChain_toNat` and `Wide.chainCV_toNat` connect the last
block, with and without ROOT, to #6961's `Swar.chunkOutputNat`.
-/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Chunk1024

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Wide
open Silmaril.Proofs.Crypto.Blake3.Wide
open Silmaril.Crypto.Blake3.Swar (Rows Msg)

theorem width1 : width 1 = ⟨0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff,
    0x10000000000000000000000000000000000000000000000000000000000000001,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 64, 128, 192, 1,
    Chunk1024.ivA, Chunk1024.ivB⟩ := by
  simp only [width, Width.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem round_eq (a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) :
    Chunk1024.round a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 =
      Wide.round (width 1) ⟨a, b, c, d⟩ ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15⟩ := by
  rw [width1]; rfl

theorem step_eq (a b d blk : Nat) :
    Chunk1024.step a b d blk = stepW (width 1) a b d (Swar.Msg.ofNat blk) := by
  rw [width1]; rfl

/-! ## One block -/

theorem word_shift (v t i : Nat) :
    Swar.word (Nat.shiftRight v (512 * t)) i = Swar.word v (16 * t + i) := by
  simp only [Swar.word, Nat.shiftRight_eq', ← Nat.shiftRight_add]; congr 2; ring

theorem msg_eq (v t : Nat) :
    Swar.Msg.ofNat (Nat.shiftRight v (512 * t)) = msgW 1 (fun _ => blockOf v t) := by
  have h : ∀ i < 16, Swar.word (Nat.shiftRight v (512 * t)) i = slots 1 (fun _ => (blockOf v t)[i]!) := by
    intro i hi
    simp only [slots, planeP_succ, planeP_zero, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    rw [word_shift, getElem!_pos _ i hi, blockOf_toNat v t hi]
  simp only [Swar.Msg.ofNat, msgW]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide),
    h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide),
    h 15 (by decide)]
  rfl

/-- The `d` row of a chunk block with counter `chunk` and flags `f`. -/
theorem dRow_eq (chunk f : Nat) (hf : f < 2 ^ 32) (C : CV) (B : Block) :
    Nat.add (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (Nat.shiftLeft f 192) =
      wrow 1 (fun l _ => dLane ⟨C, B, UInt64.ofNat chunk, 64, UInt32.ofNat f⟩ l) := by
  rw [wrow_one, Swar.gather_eq]
  simp only [dLane, Swar.rowU, Swar.rowN, Nat.add_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
    Nat.reduceMod, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat,
    UInt32.toNat_ofNat_of_lt' hf, Swar.word_toNat_zero, Swar.word_one, Nat.shiftRight_eq_div_pow]
  have h1 : (UInt64.ofNat chunk).toNat = chunk % 2 ^ 64 := by simp
  rw [h1, show (32 % 2 ^ 64 % 64 : Nat) = 32 from rfl, show (64 : UInt32).toNat = 64 from rfl]
  omega

theorem dRow0_eq (chunk : Nat) (C : CV) (B : Block) :
    Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0 =
      wrow 1 (fun l _ => dLane ⟨C, B, UInt64.ofNat chunk, 64, 0⟩ l) := by
  have := dRow_eq chunk 0 (by decide) C B
  simpa [Nat.add_eq, Nat.shiftLeft_eq] using this

theorem dRoot_eq (C : CV) (B : Block) :
    Swar.gather 0 0 64 10 = wrow 1 (fun l _ => dLane ⟨C, B, UInt64.ofNat 0, 64, 10⟩ l) := by
  have := dRow_eq 0 10 (by decide) C B
  rw [show UInt32.ofNat 10 = 10 from rfl] at this
  rw [← this]
  decide

/-- One block on rows. -/
theorem step_spec (C : CV) (inp : Input) (hcv : inp.cv = C) (d blk : Nat)
    (hd : d = wrow 1 (fun l _ => dLane inp l)) (hm : Swar.Msg.ofNat blk = msgW 1 (fun _ => inp.block)) :
    Chunk1024.step (cvRowsW 1 (fun _ => C)).a (cvRowsW 1 (fun _ => C)).b d blk =
      cvRowsW 1 (fun _ => compress32 inp) := by
  subst hcv
  rw [step_eq, hd, hm]
  have := stepW_eq 1 (fun _ => inp)
  simp only [cvRowsW]
  exact this

theorem ivA_rows : Chunk1024.ivA = (cvRowsW 1 (fun _ => iv)).a := by
  have h := ivA_eq 1
  rw [width1] at h
  simp only [cvRowsW]
  exact h

theorem ivB_rows : Chunk1024.ivB = (cvRowsW 1 (fun _ => iv)).b := by
  have h := ivB_eq 1
  rw [width1] at h
  simp only [cvRowsW]
  exact h

/-! ## The sixteen blocks -/

theorem block_step (v chunk t : Nat) (f : Nat) (hf : f < 2 ^ 32) (hft : UInt32.ofNat f = flagsOf t) :
    Chunk1024.step (cvRowsW 1 (fun _ => chainCV v chunk t)).a (cvRowsW 1 (fun _ => chainCV v chunk t)).b
      (Nat.add (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (Nat.shiftLeft f 192))
      (Nat.shiftRight v (512 * t)) = cvRowsW 1 (fun _ => chainCV v chunk (t + 1)) :=
  step_spec _ ⟨chainCV v chunk t, blockOf v t, UInt64.ofNat chunk, 64, flagsOf t⟩ rfl _ _
    (by rw [dRow_eq chunk f hf, hft]) (msg_eq v t)

/-- The rows after blocks `0 … 14`. -/
theorem chain15 (v chunk : Nat) :
    (Nat.rec (motive := fun _ => Nat → Rows → Rows) (fun _ r => r)
      (fun _ ih t r => ih (Nat.succ t) (Chunk1024.step r.a r.b
        (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (Nat.shiftRight v (Nat.mul 512 t)))) 14 1
      (Chunk1024.step Chunk1024.ivA Chunk1024.ivB
        (Nat.add (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (Nat.shiftLeft 1 192)) v)) =
      cvRowsW 1 (fun _ => chainCV v chunk 15) := by
  have h0 : Chunk1024.step Chunk1024.ivA Chunk1024.ivB
      (Nat.add (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (Nat.shiftLeft 1 192)) v =
      cvRowsW 1 (fun _ => chainCV v chunk 1) := by
    have := block_step v chunk 0 1 (by decide) rfl
    rw [show Nat.shiftRight v (512 * 0) = v by simp] at this
    rw [← this, ivA_rows, ivB_rows]
    rfl
  have hmid : ∀ n t, 1 ≤ t → t + n ≤ 15 →
      (Nat.rec (motive := fun _ => Nat → Rows → Rows) (fun _ r => r)
        (fun _ ih t r => ih (Nat.succ t) (Chunk1024.step r.a r.b
          (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (Nat.shiftRight v (Nat.mul 512 t)))) n t
        (cvRowsW 1 (fun _ => chainCV v chunk t))) = cvRowsW 1 (fun _ => chainCV v chunk (t + n)) := by
    intro n
    induction n with
    | zero => intro t _ _; rfl
    | succ n ih =>
      intro t h1 h2
      show (Nat.rec (motive := fun _ => Nat → Rows → Rows) (fun _ r => r) _ n (Nat.succ t) _) = _
      have := block_step v chunk t 0 (by decide) (flags0.mpr ⟨by omega, by omega⟩)
      rw [show Nat.add (Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0) (Nat.shiftLeft 0 192) =
        Swar.gather (Swar.word chunk 0) (Swar.word chunk 1) 64 0 by simp [Nat.add_eq, Nat.shiftLeft_eq]] at this
      rw [Nat.mul_eq, this, ih (t + 1) (by omega) (by omega), show t + 1 + n = t + (n + 1) by ring]
  rw [h0, hmid 14 1 (by decide) (by decide)]

/-! ## The root output -/

/-- The remaining blocks `t …` of a chunk, the last one with ROOT and counter `0`. -/
def chainFromRoot (v ctr : Nat) : Nat → Nat → CV → CV
  | t, 0, cv => compress32 ⟨cv, blockOf v t, UInt64.ofNat 0, 64, 10⟩
  | t, m + 1, cv => chainFromRoot v ctr (t + 1) m (compress32 ⟨cv, blockOf v t, UInt64.ofNat ctr, 64, flagsOf t⟩)

theorem chainFromRoot_chainCV (v ctr : Nat) : ∀ m t,
    chainFromRoot v ctr t m (chainCV v ctr t) =
      compress32 ⟨chainCV v ctr (t + m), blockOf v (t + m), UInt64.ofNat 0, 64, 10⟩ := by
  intro m
  induction m with
  | zero => intro t; rfl
  | succ m ih =>
    intro t
    show chainFromRoot v ctr (t + 1) m (chainCV v ctr (t + 1)) = _
    rw [ih (t + 1), show t + 1 + m = t + (m + 1) by ring]

theorem chunkChainNat_root (v ctr : Nat) : ∀ m t (cv : CV), m + t = 15 →
    Swar.chunkChainNat true ctr m (decide (t = 0)) (CV.toO256 cv).toNat (64 * (m + 1))
        ((v % 2 ^ 8192) >>> (512 * t)) =
      (CV.toO256 (chainFromRoot v ctr t m cv)).toNat := by
  intro m
  induction m with
  | zero =>
    intro t cv h
    obtain rfl : t = 15 := by omega
    show Swar.compressNat (CV.toO256 cv).toNat ((v % 2 ^ 8192) >>> (512 * 15)) 0 64 10 = _
    rw [compress_block cv v 0 15 _ 10 (by decide) (fun i hi => word_block v 15 i (by omega))]
    rfl
  | succ m ih =>
    intro t cv h
    simp only [Swar.chunkChainNat, chainFromRoot]
    have hb : ∀ i < 16, Swar.word (Nat.mod ((v % 2 ^ 8192) >>> (512 * t)) (2 ^ 512)) i =
        Swar.word v (16 * t + i) := by
      intro i hi
      rw [Swar.mod_eq', Swar.word_mod_two_pow (by omega), word_block v t i (by omega)]
    have hf : (if decide (t = 0) = true then 1 else 0) < 2 ^ 32 := by
      by_cases h0 : t = 0 <;> simp [h0]
    have hmin : Nat.min (64 * (m + 1 + 1)) 64 = 64 := by simp
    rw [hmin, compress_block cv v ctr t _ _ hf hb]
    have hft : UInt32.ofNat (if decide (t = 0) = true then 1 else 0) = flagsOf t := by
      unfold flagsOf; by_cases h0 : t = 0 <;> simp [h0, show t ≠ 15 by omega]
    rw [hft]
    have e1 : Nat.sub (64 * (m + 1 + 1)) 64 = 64 * (m + 1) := by
      show 64 * (m + 1 + 1) - 64 = _; omega
    have e2 : Nat.shiftRight ((v % 2 ^ 8192) >>> (512 * t)) 512 = (v % 2 ^ 8192) >>> (512 * (t + 1)) := by
      rw [Nat.shiftRight_eq', ← Nat.shiftRight_add, show 512 * t + 512 = 512 * (t + 1) by ring]
    have ih' := ih (t + 1) (compress32 ⟨cv, blockOf v t, UInt64.ofNat ctr, 64, flagsOf t⟩) (by omega)
    simp only [show decide (t + 1 = 0) = false by simp] at ih'
    rw [e1, e2, ih']

set_option exponentiation.threshold 8192 in
theorem rootChain_toNat (v ctr : Nat) :
    (CV.toO256 (compress32 ⟨chainCV v ctr 15, blockOf v 15, UInt64.ofNat 0, 64, 10⟩)).toNat =
      Swar.chunkOutputNat true ctr 1024 v := by
  rw [show chainCV v ctr 15 = chainCV v ctr (0 + 15) from rfl, ← chainFromRoot_chainCV v ctr 15 0,
    show chainCV v ctr 0 = iv from rfl]
  have := chunkChainNat_root v ctr 15 0 iv (by decide)
  simp only [Nat.mul_zero, Nat.shiftRight_zero] at this
  rw [← this]
  rfl

/-! ## `compress1024` -/

theorem compress1024_eq (root : Bool) (chunk v : Nat) :
    Chunk1024.compress1024 root chunk v = Swar.chunkOutputNat root chunk 1024 v := by
  unfold Chunk1024.compress1024
  simp only []
  rw [chain15]
  cases root with
  | false =>
    have := block_step v chunk 15 2 (by decide) rfl
    simp only [ite_false, Bool.false_eq_true]
    rw [show Nat.shiftRight v 7680 = Nat.shiftRight v (512 * 15) from rfl, this, pack_cvRowsW]
    exact chainCV_toNat v chunk
  | true =>
    have := step_spec (chainCV v chunk 15) ⟨chainCV v chunk 15, blockOf v 15, UInt64.ofNat 0, 64, 10⟩ rfl
      (Swar.gather 0 0 64 10) (Nat.shiftRight v (512 * 15)) (dRoot_eq _ _) (msg_eq v 15)
    simp only [ite_true]
    rw [show Nat.shiftRight v 7680 = Nat.shiftRight v (512 * 15) from rfl, this, pack_cvRowsW]
    exact rootChain_toNat v chunk

end Silmaril.Proofs.Crypto.Blake3.Chunk1024

namespace Silmaril.Proofs.Crypto.Blake3.Chunk1024

open Silmaril.Crypto Silmaril.Crypto.Blake3

theorem chunkTree_1024 (bytes : Bytes) (h : bytes.length = 1024) :
    chunkTree 1024 0 bytes = .leaf ⟨0, bytes⟩ := by
  unfold chunkTree
  rw [h, show chunkCount 1024 1024 = 1 from rfl, BinTree.balanced]
  simp [chunkAt, List.take_of_length_le, h]

theorem hashSwar_eq (bytes : Bytes) (h : bytes.length = 1024) :
    Swar.hashSwar bytes =
      digestBytes (O256.toCV (BitVec.ofNat 256 (Chunk1024.compress1024 true 0 (KBytes.leVal bytes)))) := by
  unfold Swar.hashSwar
  rw [chunkTree_1024 bytes h, compress1024_eq]
  show digestBytes (O256.toCV (BitVec.ofNat 256 (Swar.chunkOutputNat true 0 bytes.length (KBytes.leVal bytes)))) = _
  rw [h]

end Silmaril.Proofs.Crypto.Blake3.Chunk1024
