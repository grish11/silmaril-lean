module

public import Silmaril.Machine.AArch64.Decode.Defs
import Silmaril.Proofs.Machine.AArch64.Decode.WellFormed

/-!
# AArch64 decoder: what `decode` gives for given words and for whole classes

* **Field helpers.** `Width.ofSf_zero`, `Width.ofSf_one` (`datasize = 32 << UInt(sf)`),
  `AddSubOp.ofOp_zero`, `AddSubOp.ofOp_one`, and `decodeShift_lsl`, `decodeShift_lsr`,
  `decodeShift_asr`, `decodeShift_ror` (Arm's `DecodeShift`).
* **Fixture words.** `decode_2b010000`, `decode_5a9f3000`, `decode_d65f03c0`,
  `decode_6b01001f`, `decode_5400008b`, `decode_6b02001f`, `decode_1a82d000`,
  `decode_2a0103e0`, `decode_aa0003e1`, `decode_cb000020`: the ten words of the pinned
  listing `tools/aarch64-difftest/fixtures/pinned/words.txt` that the model decodes. The
  other five words of the listing are two LDRB words, a CBZ, a CBNZ and a MOVZ, which the
  model does not decode; `decode_340000c1` below is the CBZ.
* **Non-zero shifts.** `decode_8b020c20`, `decode_6b857c83`, `decode_ab48fce6`,
  `decode_8b008000`, including the largest 32-bit amount (31) and a 64-bit amount of 32.
* **Conditional branches.** `decode_54ffffe0`, `decode_54fffdcd` (backward: `imm19` is
  negative as a signed number), `decode_54000000` (offset 0), `decode_5400002e` (AL).
* **ORR.** `decode_aa020023`, `decode_2a020023` (three different registers, at both data
  sizes), `decode_aa021020`, `decode_aac20c20`, `decode_2a427c20`, `decode_2a821020` (LSL,
  ROR, LSR by the largest 32-bit amount, and ASR), `decode_2a02003f` (register 31 as the
  destination).
* **Words that give `none`.** `decode_0bc00000`, `decode_ebc10000`, `decode_0b008000`
  (add/subtract UNDEFINED), `decode_0b200000` (extended register, not modelled),
  `decode_7a9f3000`, `decode_5a9f3800` (conditional select UNALLOCATED),
  `decode_5a9f3400`, `decode_1a82d400` (CSNEG, CSINC: not modelled), `decode_d65f03c1`
  (branch register UNALLOCATED), `decode_d61f03c0` (BR: not modelled), `decode_2a028020`
  (logical UNDEFINED), `decode_0a010000`, `decode_0a210000`, `decode_2a2103e0`,
  `decode_4a010000`, `decode_4a210000`, `decode_6a010000`, `decode_6a210000` (AND, BIC,
  ORN, EOR, EON, ANDS, BICS, the seven instructions of the logical class that are not
  modelled, one word each), `decode_5400009b` (BC.cond: not modelled), `decode_340000c1`
  (CBZ, whose bits 28:24 are those of B.cond and whose bits 31:29 are not: not modelled).
* **Diagram form.** For every word written as its encoding diagram with free fields:
  `decode_addSubShifted_shift_eq_three` and `decode_addSubShifted_w32_imm6_high` (the two
  UNDEFINED cases of add/subtract give `none`), `decode_addSubShifted_w64`,
  `decode_addSubShifted_w32` (every other add/subtract word decodes to its fields),
  `decode_orr_w32_imm6_high` (the UNDEFINED case of ORR gives `none`), `decode_orr_w64`,
  `decode_orr_w32` (every other ORR word decodes to its fields),
  `decode_logicalShifted_not_orr` (every word of the logical class that is not an ORR word
  gives `none`), `decode_bCond`,
  `decode_bcCond_none` (every B.cond word decodes to its fields, and every BC.cond word
  gives `none`), `decode_csel`, `decode_csinv`, `decode_ret`.
* **Well-formed results.** `decode_addSubShifted_wellFormed`: a decoded add/subtract
  instruction never has the ROR shift, and at 32 bits its amount is below 32.
  `decode_logicalShifted_wellFormed`: a decoded logical (shifted register) instruction has,
  at 32 bits, an amount below 32; its shift may be ROR.

The field helpers are `@[simp]`. The concrete words are checked by `decide`. The
diagram-form proofs push each `extractLsb'` cut through the appends with
`BitVec.extractLsb'_append_eq_of_le` and `BitVec.extractLsb'_append_eq_of_add_le`, side
conditions by `omega`, then finish with `simp`. (With `BitVec.extractLsb'_append_eq_ite`,
as in the RV64 decoder, `simp` exceeds its step limit on the ten-field add/subtract
words.) The proofs of `decode_addSubShifted_wellFormed` and
`decode_logicalShifted_wellFormed` are in
`Silmaril.Proofs.Machine.AArch64.Decode.WellFormed`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-! ## Field helpers -/

/-- `sf = 0`: 32-bit. -/
@[simp] theorem Width.ofSf_zero : Width.ofSf 0#1 = .w32 := rfl
/-- `sf = 1`: 64-bit. -/
@[simp] theorem Width.ofSf_one : Width.ofSf 1#1 = .w64 := rfl
/-- `op = 0`: ADD, ADDS. -/
@[simp] theorem AddSubOp.ofOp_zero : AddSubOp.ofOp 0#1 = .add := rfl
/-- `op = 1`: SUB, SUBS. -/
@[simp] theorem AddSubOp.ofOp_one : AddSubOp.ofOp 1#1 = .sub := rfl
/-- `DecodeShift('00') = ShiftType_LSL`. -/
@[simp] theorem decodeShift_lsl : decodeShift 0b00#2 = .lsl := rfl
/-- `DecodeShift('01') = ShiftType_LSR`. -/
@[simp] theorem decodeShift_lsr : decodeShift 0b01#2 = .lsr := rfl
/-- `DecodeShift('10') = ShiftType_ASR`. -/
@[simp] theorem decodeShift_asr : decodeShift 0b10#2 = .asr := rfl
/-- `DecodeShift('11') = ShiftType_ROR`. -/
@[simp] theorem decodeShift_ror : decodeShift 0b11#2 = .ror := rfl

/-! ## Fixture words -/

/-- `ADDS W0, W0, W1` (`sat_add_u32`). -/
theorem decode_2b010000 :
    decode 0x2b010000#32 = some (.addSubShifted .w32 .add true 0#5 0#5 1#5 .lsl 0#6) := by
  decide

/-- `CSINV W0, W0, WZR, CC` (`sat_add_u32`). -/
theorem decode_5a9f3000 :
    decode 0x5a9f3000#32 = some (.condSelect .w32 .csinv 0#5 0#5 31#5 0b0011#4) := by
  decide

/-- `RET` (X30) (all three fixtures). -/
theorem decode_d65f03c0 : decode 0xd65f03c0#32 = some (.ret 30#5) := by decide

/-- `CMP W0, W1`, that is `SUBS WZR, W0, W1` (`clamp_i32`). -/
theorem decode_6b01001f :
    decode 0x6b01001f#32 = some (.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6) := by
  decide

/-- `B.LT` to the address 16 bytes after the instruction (`clamp_i32`): `cond = 1011` and
`imm19 = 4`, and `4 * 4 = 16`. -/
theorem decode_5400008b : decode 0x5400008b#32 = some (.bCond 0b1011#4 4#19) := by decide

/-- `CMP W0, W2` (`clamp_i32`). -/
theorem decode_6b02001f :
    decode 0x6b02001f#32 = some (.addSubShifted .w32 .sub true 31#5 0#5 2#5 .lsl 0#6) := by
  decide

/-- `CSEL W0, W0, W2, LE` (`clamp_i32`). -/
theorem decode_1a82d000 :
    decode 0x1a82d000#32 = some (.condSelect .w32 .csel 0#5 0#5 2#5 0b1101#4) := by
  decide

/-- `MOV W0, W1`, that is `ORR W0, WZR, W1` (`clamp_i32`). -/
theorem decode_2a0103e0 :
    decode 0x2a0103e0#32 = some (.logicalShifted .w32 .orr 0#5 31#5 1#5 .lsl 0#6) := by
  decide

/-- `MOV X1, X0`, that is `ORR X1, XZR, X0` (`strlen`). -/
theorem decode_aa0003e1 :
    decode 0xaa0003e1#32 = some (.logicalShifted .w64 .orr 1#5 31#5 0#5 .lsl 0#6) := by
  decide

/-- `SUB X0, X1, X0` (`strlen`). -/
theorem decode_cb000020 :
    decode 0xcb000020#32 = some (.addSubShifted .w64 .sub false 0#5 1#5 0#5 .lsl 0#6) := by
  decide

/-! ## Non-zero shifts -/

/-- `ADD X0, X1, X2, LSL #3`. -/
theorem decode_8b020c20 :
    decode 0x8b020c20#32 = some (.addSubShifted .w64 .add false 0#5 1#5 2#5 .lsl 3#6) := by
  decide

/-- `SUBS W3, W4, W5, ASR #31` (the largest 32-bit amount). -/
theorem decode_6b857c83 :
    decode 0x6b857c83#32 = some (.addSubShifted .w32 .sub true 3#5 4#5 5#5 .asr 31#6) := by
  decide

/-- `ADDS X6, X7, X8, LSR #63`. -/
theorem decode_ab48fce6 :
    decode 0xab48fce6#32 = some (.addSubShifted .w64 .add true 6#5 7#5 8#5 .lsr 63#6) := by
  decide

/-- `ADD X0, X0, X0, LSL #32` (allowed at 64 bits). -/
theorem decode_8b008000 :
    decode 0x8b008000#32 = some (.addSubShifted .w64 .add false 0#5 0#5 0#5 .lsl 32#6) := by
  decide

/-! ## Conditional branches -/

/-- `B.EQ` to the address 4 bytes before the instruction: `imm19 = 0x7FFFF`, which is `-1`
as a signed 19-bit number, and `4 * -1 = -4`. -/
theorem decode_54ffffe0 : decode 0x54ffffe0#32 = some (.bCond 0b0000#4 0x7ffff#19) := by
  decide

/-- `B.LE` to the address `0x48` bytes before the instruction: `imm19 = 0x7FFEE`, which is
`-18` as a signed 19-bit number, and `4 * -18 = -72 = -0x48`. -/
theorem decode_54fffdcd : decode 0x54fffdcd#32 = some (.bCond 0b1101#4 0x7ffee#19) := by
  decide

/-- `B.EQ` to the instruction itself: `imm19 = 0`. -/
theorem decode_54000000 : decode 0x54000000#32 = some (.bCond 0b0000#4 0#19) := by decide

/-- `B.AL` to the next instruction: `cond = 1110` and `imm19 = 1`. -/
theorem decode_5400002e : decode 0x5400002e#32 = some (.bCond 0b1110#4 1#19) := by decide

/-! ## ORR (shifted register) -/

/-- `ORR X3, X1, X2`. -/
theorem decode_aa020023 :
    decode 0xaa020023#32 = some (.logicalShifted .w64 .orr 3#5 1#5 2#5 .lsl 0#6) := by
  decide

/-- `ORR W3, W1, W2`. -/
theorem decode_2a020023 :
    decode 0x2a020023#32 = some (.logicalShifted .w32 .orr 3#5 1#5 2#5 .lsl 0#6) := by
  decide

/-- `ORR X0, X1, X2, LSL #4`. -/
theorem decode_aa021020 :
    decode 0xaa021020#32 = some (.logicalShifted .w64 .orr 0#5 1#5 2#5 .lsl 4#6) := by
  decide

/-- `ORR X0, X1, X2, ROR #3`: `shift = 11` is ROR here, where add/subtract has
UNDEFINED. -/
theorem decode_aac20c20 :
    decode 0xaac20c20#32 = some (.logicalShifted .w64 .orr 0#5 1#5 2#5 .ror 3#6) := by
  decide

/-- `ORR W0, W1, W2, LSR #31` (the largest 32-bit amount). -/
theorem decode_2a427c20 :
    decode 0x2a427c20#32 = some (.logicalShifted .w32 .orr 0#5 1#5 2#5 .lsr 31#6) := by
  decide

/-- `ORR W0, W1, W2, ASR #4`. -/
theorem decode_2a821020 :
    decode 0x2a821020#32 = some (.logicalShifted .w32 .orr 0#5 1#5 2#5 .asr 4#6) := by
  decide

/-- `ORR WZR, W1, W2`: register 31 as the destination. -/
theorem decode_2a02003f :
    decode 0x2a02003f#32 = some (.logicalShifted .w32 .orr 31#5 1#5 2#5 .lsl 0#6) := by
  decide

/-! ## Words that give `none` -/

/-- Add/subtract class with `shift = 11`: UNDEFINED. -/
theorem decode_0bc00000 : decode 0x0bc00000#32 = none := by decide
/-- SUBS (64-bit) with `shift = 11`: UNDEFINED. -/
theorem decode_ebc10000 : decode 0xebc10000#32 = none := by decide
/-- ADD (32-bit) with `imm6 = 32` (`sf = 0`, `imm6[5] = 1`): UNDEFINED. -/
theorem decode_0b008000 : decode 0x0b008000#32 = none := by decide
/-- Bit 21 set: add/subtract (extended register), not modelled. -/
theorem decode_0b200000 : decode 0x0b200000#32 = none := by decide
/-- Conditional select with `S = 1`: UNALLOCATED. -/
theorem decode_7a9f3000 : decode 0x7a9f3000#32 = none := by decide
/-- `CSNEG W0, W0, WZR, CC`: not modelled. -/
theorem decode_5a9f3400 : decode 0x5a9f3400#32 = none := by decide
/-- `CSINC W0, W0, W2, LE`: not modelled. -/
theorem decode_1a82d400 : decode 0x1a82d400#32 = none := by decide
/-- Conditional select with `op2 = 10`: UNALLOCATED. -/
theorem decode_5a9f3800 : decode 0x5a9f3800#32 = none := by decide
/-- The RET form with `op4 = 00001`: UNALLOCATED. -/
theorem decode_d65f03c1 : decode 0xd65f03c1#32 = none := by decide
/-- `BR X30`: not modelled. -/
theorem decode_d61f03c0 : decode 0xd61f03c0#32 = none := by decide
/-- ORR (32-bit) with `imm6 = 32` (`sf = 0`, `imm6[5] = 1`): UNDEFINED. -/
theorem decode_2a028020 : decode 0x2a028020#32 = none := by decide
/-- `AND W0, W0, W1` (`opc = 00`, `N = 0`): not modelled. -/
theorem decode_0a010000 : decode 0x0a010000#32 = none := by decide
/-- `BIC W0, W0, W1` (`opc = 00`, `N = 1`): not modelled. -/
theorem decode_0a210000 : decode 0x0a210000#32 = none := by decide
/-- `MVN W0, W1`, that is `ORN W0, WZR, W1` (`opc = 01`, `N = 1`): not modelled. It differs
from the ORR word `2a0103e0` in bit 21 alone. -/
theorem decode_2a2103e0 : decode 0x2a2103e0#32 = none := by decide
/-- `EOR W0, W0, W1` (`opc = 10`, `N = 0`): not modelled. -/
theorem decode_4a010000 : decode 0x4a010000#32 = none := by decide
/-- `EON W0, W0, W1` (`opc = 10`, `N = 1`): not modelled. -/
theorem decode_4a210000 : decode 0x4a210000#32 = none := by decide
/-- `ANDS W0, W0, W1` (`opc = 11`, `N = 0`): not modelled. -/
theorem decode_6a010000 : decode 0x6a010000#32 = none := by decide
/-- `BICS W0, W0, W1` (`opc = 11`, `N = 1`): not modelled. -/
theorem decode_6a210000 : decode 0x6a210000#32 = none := by decide
/-- `BC.LT` (`o0 = 1`, FEAT_HBC), the word `5400008b` with bit 4 set: not modelled. -/
theorem decode_5400009b : decode 0x5400009b#32 = none := by decide
/-- `CBZ W1` to the address 24 bytes after the instruction (`strlen`): not modelled. Its
bits 28:24 are `10100`, as for B.cond, and its bits 31:29 are `001` where the conditional
branch class has `010`: it is in the class compare and branch (immediate). -/
theorem decode_340000c1 : decode 0x340000c1#32 = none := by decide

/-! ## Diagram form: every word of a class -/

/-- Every add/subtract (shifted register) word with `shift = 11` gives `none` (UNDEFINED). -/
theorem decode_addSubShifted_shift_eq_three (sf op s : BitVec 1) (rm : Reg) (imm6 : BitVec 6)
    (rn rd : Reg) :
    decode (sf ++ op ++ s ++ 0b01011#5 ++ 0b11#2 ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd) = none := by
  simp (disch := omega) only [decode, decodeAddSubShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-- Every 32-bit add/subtract (shifted register) word with `imm6[5] = 1` (an amount of 32
or more) gives `none` (UNDEFINED). -/
theorem decode_addSubShifted_w32_imm6_high (op s : BitVec 1) (shift : BitVec 2) (rm : Reg)
    (imm5 : BitVec 5) (rn rd : Reg) :
    decode (0#1 ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ (1#1 ++ imm5) ++ rn ++ rd)
      = none := by
  simp (disch := omega) only [decode, decodeAddSubShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp

/-- Every 64-bit add/subtract (shifted register) word with `shift ≠ 11` decodes to its
fields. -/
theorem decode_addSubShifted_w64 (op s : BitVec 1) (shift : BitVec 2) (rm : Reg)
    (imm6 : BitVec 6) (rn rd : Reg) (hshift : shift ≠ 0b11#2) :
    decode (1#1 ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd)
      = some (.addSubShifted .w64 (AddSubOp.ofOp op) (s == 1#1) rd rn rm (decodeShift shift)
          imm6) := by
  simp (disch := omega) only [decode, decodeAddSubShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp [hshift, Width.ofSf]

/-- Every 32-bit add/subtract (shifted register) word with `shift ≠ 11` and `imm6[5] = 0`
(an amount below 32) decodes to its fields. -/
theorem decode_addSubShifted_w32 (op s : BitVec 1) (shift : BitVec 2) (rm : Reg)
    (imm5 : BitVec 5) (rn rd : Reg) (hshift : shift ≠ 0b11#2) :
    decode (0#1 ++ op ++ s ++ 0b01011#5 ++ shift ++ 0#1 ++ rm ++ (0#1 ++ imm5) ++ rn ++ rd)
      = some (.addSubShifted .w32 (AddSubOp.ofOp op) (s == 1#1) rd rn rm (decodeShift shift)
          (0#1 ++ imm5)) := by
  simp (disch := omega) only [decode, decodeAddSubShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hshift, Width.ofSf]

/-- Every 32-bit ORR (shifted register) word with `imm6[5] = 1` (an amount of 32 or more)
gives `none` (UNDEFINED). -/
theorem decode_orr_w32_imm6_high (shift : BitVec 2) (rm : Reg) (imm5 : BitVec 5)
    (rn rd : Reg) :
    decode (0#1 ++ 0b01#2 ++ 0b01010#5 ++ shift ++ 0#1 ++ rm ++ (1#1 ++ imm5) ++ rn ++ rd)
      = none := by
  simp (disch := omega) only [decode, decodeLogicalShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp

/-- Every 64-bit ORR (shifted register) word (`opc = 01`, `N = 0`) decodes to its fields,
with any of the four shifts. -/
theorem decode_orr_w64 (shift : BitVec 2) (rm : Reg) (imm6 : BitVec 6) (rn rd : Reg) :
    decode (1#1 ++ 0b01#2 ++ 0b01010#5 ++ shift ++ 0#1 ++ rm ++ imm6 ++ rn ++ rd)
      = some (.logicalShifted .w64 .orr rd rn rm (decodeShift shift) imm6) := by
  simp (disch := omega) only [decode, decodeLogicalShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp [Width.ofSf]

/-- Every 32-bit ORR (shifted register) word (`opc = 01`, `N = 0`) with `imm6[5] = 0` (an
amount below 32) decodes to its fields, with any of the four shifts. -/
theorem decode_orr_w32 (shift : BitVec 2) (rm : Reg) (imm5 : BitVec 5) (rn rd : Reg) :
    decode (0#1 ++ 0b01#2 ++ 0b01010#5 ++ shift ++ 0#1 ++ rm ++ (0#1 ++ imm5) ++ rn ++ rd)
      = some (.logicalShifted .w32 .orr rd rn rm (decodeShift shift) (0#1 ++ imm5)) := by
  simp (disch := omega) only [decode, decodeLogicalShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [Width.ofSf]

/-- Every word of the logical (shifted register) class that is not an ORR word gives
`none`: with `(opc, N)` other than `(01, 0)` it is AND, BIC, ORN, EOR, EON, ANDS or BICS,
which are not modelled, or the UNDEFINED case of one of them. -/
theorem decode_logicalShifted_not_orr (sf : BitVec 1) (opc shift : BitVec 2) (n : BitVec 1)
    (rm : Reg) (imm6 : BitVec 6) (rn rd : Reg) (notOrr : ¬ (opc = 0b01#2 ∧ n = 0#1)) :
    decode (sf ++ opc ++ 0b01010#5 ++ shift ++ n ++ rm ++ imm6 ++ rn ++ rd) = none := by
  simp (disch := omega) only [decode, decodeLogicalShifted, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp [notOrr]

/-- Every B.cond word (`o0 = 0`) decodes to its two fields. -/
theorem decode_bCond (imm19 : BitVec 19) (cond : BitVec 4) :
    decode (0b01010100#8 ++ imm19 ++ 0#1 ++ cond) = some (.bCond cond imm19) := by
  simp (disch := omega) only [decode, decodeCondBranch, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-- Every BC.cond word (`o0 = 1`, FEAT_HBC) gives `none`: not modelled. -/
theorem decode_bcCond_none (imm19 : BitVec 19) (cond : BitVec 4) :
    decode (0b01010100#8 ++ imm19 ++ 1#1 ++ cond) = none := by
  simp (disch := omega) only [decode, decodeCondBranch, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-- Every CSEL word (`op = 0`, `S = 0`, `op2 = 00`) decodes to its fields. -/
theorem decode_csel (sf : BitVec 1) (rm : Reg) (cond : BitVec 4) (rn rd : Reg) :
    decode (sf ++ 0#1 ++ 0#1 ++ 0b11010100#8 ++ rm ++ cond ++ 0b00#2 ++ rn ++ rd)
      = some (.condSelect (Width.ofSf sf) .csel rd rn rm cond) := by
  simp (disch := omega) only [decode, decodeCondSelect, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-- Every CSINV word (`op = 1`, `S = 0`, `op2 = 00`) decodes to its fields. -/
theorem decode_csinv (sf : BitVec 1) (rm : Reg) (cond : BitVec 4) (rn rd : Reg) :
    decode (sf ++ 1#1 ++ 0#1 ++ 0b11010100#8 ++ rm ++ cond ++ 0b00#2 ++ rn ++ rd)
      = some (.condSelect (Width.ofSf sf) .csinv rd rn rm cond) := by
  simp (disch := omega) only [decode, decodeCondSelect, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-- Every RET word (`opc = 0010`, `op2 = 11111`, `op3 = 000000`, `op4 = 00000`) decodes to
`.ret Rn`. -/
theorem decode_ret (rn : Reg) :
    decode (0b1101011#7 ++ 0b0010#4 ++ 0b11111#5 ++ 0#6 ++ rn ++ 0#5) = some (.ret rn) := by
  simp (disch := omega) only [decode, decodeRet, BitVec.extractLsb'_append_eq_of_le,
    BitVec.extractLsb'_append_eq_of_add_le]
  simp

/-! ## Well-formed results -/

/-- `decode` never produces an add/subtract instruction with the ROR shift, nor a 32-bit
one with an amount of 32 or more (the two UNDEFINED cases of the Decode section). -/
theorem decode_addSubShifted_wellFormed {word : BitVec 32} {w : Width} {op : AddSubOp}
    {setFlags : Bool} {rd rn rm : Reg} {shift : ShiftType} {amount : BitVec 6}
    (h : decode word = some (.addSubShifted w op setFlags rd rn rm shift amount)) :
    shift ≠ .ror ∧ (w = .w32 → amount.toNat < 32) :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_addSubShifted_wellFormed h

/-- `decode` never produces a 32-bit logical (shifted register) instruction with an amount
of 32 or more (the UNDEFINED case of the Decode section, `orr_log_shift.xml:115`). Nothing
is said about the shift: all four are allowed here, ROR too (`decode_aac20c20`). -/
theorem decode_logicalShifted_wellFormed {word : BitVec 32} {w : Width}
    {op : LogicalShiftedOp} {rd rn rm : Reg} {shift : ShiftType} {amount : BitVec 6}
    (h : decode word = some (.logicalShifted w op rd rn rm shift amount)) :
    w = .w32 → amount.toNat < 32 :=
  Silmaril.Proofs.Machine.AArch64.Decode.decode_logicalShifted_wellFormed h

end Silmaril.Machine.AArch64
