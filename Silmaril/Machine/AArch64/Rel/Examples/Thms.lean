module

public import Silmaril.Machine.AArch64.Rel.Thms
public import Silmaril.Machine.AArch64.Rel.Examples.Defs
public import Silmaril.Machine.AArch64.Step.Examples.Defs
public import Silmaril.Machine.AArch64.Step.Examples.Thms

/-!
# AArch64 written as rules: worked examples for one instruction and for a whole step

Outcomes that the rules of `Silmaril.Machine.AArch64.Rel.Defs` allow, and wrong outcomes
that they do not allow: first for `ExecRel`, one decoded instruction, then for `Step`, a
whole step. The states are those of `Silmaril.Machine.AArch64.Step.Examples.Defs`, in some
examples with one or two registers or the stack pointer written first; `ret_accepts_zr` is
for any state. The examples of B.cond and ORR use the states `branch0`, `orr0` and
`orrShift0` of `Silmaril.Machine.AArch64.Rel.Examples.Defs`. Six whole-step examples use
the first three small memories of that module, and the whole-step examples of B.cond and
ORR use its fourth, `branchMemory`. They are evidence for `ExecRel` and `Step` themselves:
no proof here goes through `Instr.exec`, `MState.step`, `ExecRel.iff_exec` or
`Step.iff_step`.

* **RET.** `ret_accepts`, `ret_accepts_far`, `ret_accepts_zr`; `ret_rejects_pc_plus_four`,
  `ret_rejects_fetchFault`.
* **ADDS.** `adds_accepts`, `adds_accepts_other_rd`, `adds_accepts_negative`,
  `adds_accepts_overflow`, `adds_lsr_accepts`; `adds_rejects_upper_kept`,
  `adds_rejects_pc_not_advanced`.
* **SUBS and SUB.** `cmp_accepts`, `subs_accepts`, `sub_accepts`, `subs_accepts_rd`,
  `subs_lsr_accepts`, `sub_w32_accepts`, `sub_asr_accepts`; `cmp_rejects_borrow_carry`.
* **ADD.** `add_lsl_accepts`, `add_lsr_accepts`, `add_asr_accepts`, `add_w32_accepts`,
  `add_zr_accepts`.
* **CSEL.** `csel_holds_accepts`, `csel_else_accepts`, `csel_else_accepts_eq`,
  `csel_holds_accepts_nv`; `csel_rejects_wrong_branch`, `csel_rejects_holds_branch`.
* **CSINV.** `csinv_holds_accepts`, `csinv_else_accepts`, `csinv_else_accepts_rm`,
  `csinv_else_accepts_eq`, `csinv_holds_accepts_nv`, `csinv_zr_accepts_sp`;
  `csinv_rejects_not_left_out`, `csinv_rejects_else_branch`,
  `csinv_rejects_not_left_out_rm`.
* **B.cond.** `blt_taken_accepts`, `blt_taken_accepts_v`, `blt_taken_accepts_far`,
  `blt_not_taken_accepts`, `blt_not_taken_accepts_nv`, `beq_backward_accepts`,
  `ble_taken_accepts_z`, `blt_not_taken_accepts_z`, `ble_taken_accepts_lt`,
  `bgt_not_taken_accepts_z`, `bal_taken_accepts`, `bnv_taken_accepts`;
  `blt_taken_rejects_fallthrough`, `blt_taken_rejects_next_base`,
  `blt_taken_rejects_truncated`, `blt_not_taken_rejects_target`,
  `beq_backward_rejects_zero_extended`, `beq_backward_rejects_not_scaled`,
  `bgt_not_taken_rejects_target`, `bal_rejects_fallthrough`. `blt_taken_pc_only`: every
  outcome that retires has the registers, the stack pointer, the flags and the memory of
  the state before.
* **ORR.** `orr_accepts`, `orr_w32_accepts`, `orr_lsl_accepts`, `orr_lsl_accepts_36`,
  `orr_ror_accepts`, `orr_asr_accepts`, `orr_asr_w32_accepts`, `orr_ror_w32_accepts`,
  `orr_lsr_w32_accepts`, `orr_zr_dest_accepts`, `mov_w_accepts`, `orr_zr_rm_accepts`,
  `mov_x_accepts`; `orr_rejects_and`, `orr_rejects_eor`, `orr_w32_rejects_upper_kept`,
  `orr_lsl_rejects_unshifted`, `orr_ror_rejects_lsr`, `orr_asr_rejects_lsr`,
  `orr_asr_w32_rejects_lsr`, `orr_ror_w32_rejects_sign_extended`, `mov_w_rejects_sp`,
  `orr_zr_rm_rejects_sp`, `orr_rejects_flags_written`. `orr_keeps_flags`: every outcome
  that retires has the flags of the state before.
* **A whole step, accepted outcomes.** `step_accepts_misaligned`,
  `step_accepts_not_executable`, `step_accepts_unmapped_last_address` (`fetchFails`);
  `step_accepts_undecoded`, `step_accepts_undecoded_nonzero` (`decodeRejects`);
  `step_accepts_last_address`, `step_accepts_adds_last_address` (`lastAddress`);
  `step_accepts_adds`, `step_accepts_csinv`, `step_accepts_ret`, `step_accepts_cmp`
  (`executes`).
* **A whole step, wrong outcomes.** `step_rejects_unsupported_misaligned`,
  `step_rejects_retired_last_address`, `step_rejects_other_word`,
  `step_rejects_fetchFault_adds`, `step_rejects_ret_at_adds`,
  `step_rejects_unsupported_adds`, `step_rejects_other_word_last_address`,
  `step_rejects_zero_word`, `step_rejects_retired_adds_last_address`,
  `step_rejects_unsupported_unmapped_last_address`.
* **A whole step, the only outcome.** `step_adds_only`: every outcome the rules allow at
  the ADDS is the expected one, so a wrong outcome is refused whatever part of it is wrong.
* **The small memories.** `fetch_rejectedWord`, `fetch_lastAdds`, `fetch_empty_last`,
  `rejectedWordMemory_wellFormed`, `lastAddsMemory_wellFormed`.
* **A whole step, every outcome that retires.** `step_adds_clears_upper`,
  `step_cmp_writes_nothing`, `step_csinv_all_ones`: the facts `Step.addSub_w32_high`,
  `Step.addSub_zr_dest` and `Step.csinv_zr_else` on fixture words.
* **A whole step over B.cond and ORR.** `fetch_branch_1004`, `fetch_branch_1014`,
  `branchMemory_wellFormed`: the memory. `step_accepts_blt_taken`,
  `step_accepts_blt_not_taken`, `step_accepts_mov`: accepted outcomes.
  `step_rejects_blt_fallthrough`, `step_rejects_blt_target`, `step_rejects_unsupported_blt`,
  `step_rejects_mov_sp`: wrong outcomes. `step_blt_pc_only`, `step_mov_clears_upper`: the
  facts `Step.bCond_pc_only` and `Step.logicalShifted_w32_high` on fixture words.

Not covered by an example: the shift ROR for an add or subtract, and a 32-bit shift amount
of 32 or more. These are the two kinds of instruction that `decode` never gives
(`decode_addSubShifted_wellFormed`, `decode_logicalShifted_wellFormed`). Each of the four
shifts of ORR has an example, ROR and ASR at both data sizes.

## How the expected states are written

By hand. A state written out in this file uses a 64-bit write of a 64-bit literal, never
the model's 32-bit write. So such an example compares what a rule computes, through `X{}`
and `AddWithCarry`, with a value that does not go through the 32-bit write.

The expected state of a B.cond example is the state before with the PC set to a literal.
The addresses are worked out in the docstrings; the rule computes the target as the PC
plus `Spec.branchOffset`, a whole number times 4.

The other expected states are the hand-written states `core1`, `core2` and `second1` to
`second4` of `Silmaril.Machine.AArch64.Step.Examples.Defs`. Of these, `core1`, `core2` and
`second2` are defined there with a 32-bit write of a 32-bit literal. So `adds_accepts`,
`csinv_else_accepts` and `csel_holds_accepts` do not test the clearing of bits 63:32 by
themselves. These do, each with a destination whose bits 63:32 are not zero before:
`adds_accepts_other_rd`, `adds_accepts_negative`, `add_w32_accepts`, `subs_accepts`,
`subs_accepts_rd`, `sub_w32_accepts`, `csel_else_accepts`, `csinv_holds_accepts`,
`csinv_else_accepts_rm` and `adds_rejects_upper_kept`. Each docstring gives the arithmetic.

## How they are proved

An accepting example is the rule itself, applied to the state; the kernel computes that the
rule's outcome is the expected one.

A rejecting example is proved from the rules read backwards (`ExecRel.ret_inv`,
`ExecRel.adds_inv` and the others of `Silmaril.Machine.AArch64.Rel.Thms`). Only the rules
for that instruction can have given the outcome, and each of them gives an outcome that
differs from the wrong one in one observation: the PC, a register or the flags. For a
select or a conditional branch, the rule of the branch that is not taken is excluded by its
premise.

For a whole step, an accepting example is a rule of `Step` applied to facts that the kernel
has checked: a fact about the example memory (`fetch_1000` and the others of
`Silmaril.Machine.AArch64.Step.Examples.Thms`, or a failed fetch by
`fetch_eq_none_of_misaligned` or `fetch_eq_none_of_not_executable`), and a fact about
`decode` (`Silmaril.Machine.AArch64.Decode.Thms`). For the rule `executes` the last
argument is the accepting example for the instruction: `adds_accepts`,
`csinv_else_accepts`, `ret_accepts`, `blt_taken_accepts` and the others. A rejecting
example is proved from the rules of `Step` read backwards
(`Step.eq_fetchFault_of_fetch_none` and the others of `Silmaril.Machine.AArch64.Rel.Thms`):
the outcome of the one rule that fits the state differs from the wrong one. Five examples
apply a general fact to a fixture word: `step_adds_clears_upper`,
`step_cmp_writes_nothing`, `step_csinv_all_ones`, `step_blt_pc_only` and
`step_mov_clears_upper`. They hold for every outcome that retires, so they need no expected
state.

## What a rejecting example says

Each wrong outcome stands for one mistake a model could make, named in its docstring. A
rejecting example excludes the outcomes in its statement and no others: one outcome, or,
where the statement is for every `word` or every `next` (as in
`step_rejects_unsupported_misaligned` and `step_rejects_retired_last_address`), every
outcome of one kind. `step_adds_only` excludes every outcome but the right one. That the
rules allow exactly one outcome is `ExecRel.unique` and `ExecRel.of_exec` of
`Silmaril.Machine.AArch64.Rel.Thms`, and for a whole step `Step.unique` and `Step.of_step`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64.Rel.Examples

open Silmaril.Machine.AArch64.Step.Examples

/-! ## RET -/

/-- `RET` with X30 = `0x4000`: the PC becomes `0x4000`. Nothing else changes. -/
theorem ret_accepts :
    ExecRel (.ret 30) ⟨core2, memory⟩ (.retired ⟨core2.setPC 0x4000#64, memory⟩) :=
  .ret ⟨core2, memory⟩ 30

/-- `RET` with X30 = `0x00000001_00004000`, an address above `2^32`: the PC gets all 64
bits of the register, not only the low 32. -/
theorem ret_accepts_far :
    ExecRel (.ret 30) ⟨core2.writeX .w64 30 0x0000000100004000#64, memory⟩
      (.retired ⟨(core2.writeX .w64 30 0x0000000100004000#64).setPC 0x0000000100004000#64,
        memory⟩) :=
  .ret ⟨core2.writeX .w64 30 0x0000000100004000#64, memory⟩ 30

/-- `RET` with register 31, in any state: register 31 is the zero register here, not the
stack pointer, so the PC becomes 0 whatever SP holds. -/
theorem ret_accepts_zr (m : MState) :
    ExecRel (.ret 31) m (.retired ⟨m.core.setPC 0#64, m.memory⟩) :=
  .ret m 31

/-- The mistake: RET treated as an instruction that does not branch. The RET is at
`0x1008`, and `0x1008 + 4` is `0x100C`. The rule gives PC = X30 = `0x4000`, so the outcome
with PC = `0x100C` is not allowed. -/
theorem ret_rejects_pc_plus_four :
    ¬ ExecRel (.ret 30) ⟨core2, memory⟩ (.retired ⟨core2.setPC 0x100C#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.pc) (Outcome.retired.inj h.ret_inv)) (by decide)

/-- The mistake: a rule that faults. No rule gives `fetchFault`: every rule ends in
`retired`. So in no state does RET end with `fetchFault`. -/
theorem ret_rejects_fetchFault (m : MState) : ¬ ExecRel (.ret 30) m .fetchFault :=
  fun h => Outcome.noConfusion h.ret_inv

/-! ## ADDS -/

/-- `ADDS W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1. The whole-number sum is
`0x1_00000000`, which is `2^32`. Its low 32 bits are 0, so W0 = 0, Z = 1 and N = 0. The
result 0 is not the sum `2^32`, so C = 1. As signed numbers the sum is `-1 + 1 = 0`, and
the result read as a signed number is 0 too, so V = 0. The 32-bit write clears bits 63:32
of X0, which held `0xDEADBEEF`. The PC moves from `0x1000` to `0x1004`. -/
theorem adds_accepts :
    ExecRel (.addSubShifted .w32 .add true 0 0 1 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨core1, memory⟩) :=
  .adds ⟨core0, memory⟩ .w32 0 0 1 .lsl 0

/-- `ADDS W3, W0, W2` with W0 = `0xFFFFFFFF`, W2 = 5 and X3 = `0xAAAAAAAA_55555555` before:
three different registers, a result that is not zero, and a destination whose old value is
not zero in either half. The whole-number sum is `0x1_00000004`. Its low 32 bits are the
result 4: not negative, so N = 0, and not zero, so Z = 0. The result 4 is not the sum, so
C = 1. As signed numbers the sum is `-1 + 5 = 4`, the same as the result, so V = 0. X3
becomes `0x00000000_00000004`: nothing of its old value is left. X0 and X2 are only read.
The PC moves from `0x5000` to `0x5004`. -/
theorem adds_accepts_other_rd :
    ExecRel (.addSubShifted .w32 .add true 3 0 2 .lsl 0)
      ⟨second0.writeX .w64 3 0xAAAAAAAA55555555#64, memory⟩
      (.retired ⟨(((second0.writeX .w64 3 0xAAAAAAAA55555555#64).writeX .w64 3 0x4#64).setNZCV
        ⟨false, false, true, false⟩).setPC 0x5004#64, memory⟩) :=
  .adds ⟨second0.writeX .w64 3 0xAAAAAAAA55555555#64, memory⟩ .w32 3 0 2 .lsl 0

/-- `ADDS W0, W0, W0` with W0 = `0xFFFFFFFF`: the whole-number sum is `0x1_FFFFFFFE`. Its
low 32 bits are the result `0xFFFFFFFE`, which is `-2` as a signed number: N = 1, Z = 0.
The result is not the sum, so C = 1. As signed numbers the sum is `-1 + -1 = -2`, the same
as the result, so V = 0. Bit 31 of the result is set, and X0 is still
`0x00000000_FFFFFFFE`: the 32-bit write extends with zeros, not with the sign bit. -/
theorem adds_accepts_negative :
    ExecRel (.addSubShifted .w32 .add true 0 0 0 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨((core0.writeX .w64 0 0xFFFFFFFE#64).setNZCV ⟨true, false, true, false⟩).setPC
        0x1004#64, memory⟩) :=
  .adds ⟨core0, memory⟩ .w32 0 0 0 .lsl 0

/-- `ADDS W2, W0, W1` with W0 = `0x7FFFFFFF`, the largest positive 32-bit signed number, and
W1 = 1, all else zero. The whole-number sum is `0x80000000`, which fits in 32 bits, so the
result is the sum and C = 0. The result is `-2^31` as a signed number: N = 1, Z = 0. As
signed numbers the sum is `2^31`, which is not the result, so V = 1: signed overflow. The
PC moves from 0 to 4. -/
theorem adds_accepts_overflow :
    ExecRel (.addSubShifted .w32 .add true 2 0 1 .lsl 0)
      ⟨(zero.writeX .w64 0 0x7FFFFFFF#64).writeX .w64 1 0x1#64, memory⟩
      (.retired ⟨((((zero.writeX .w64 0 0x7FFFFFFF#64).writeX .w64 1 0x1#64).writeX .w64 2
        0x80000000#64).setNZCV ⟨true, false, false, true⟩).setPC 0x4#64, memory⟩) :=
  .adds ⟨(zero.writeX .w64 0 0x7FFFFFFF#64).writeX .w64 1 0x1#64, memory⟩ .w32 2 0 1 .lsl 0

/-- `ADDS W3, W1, W0, LSR #4` with W1 = 1 and W0 = `0xFFFFFFFF`, the low half of X0 =
`0xDEADBEEF_FFFFFFFF`. The shift is on the 32-bit value: `0xFFFFFFFF` shifted right by 4 is
`0x0FFFFFFF`, with zeros coming in at the top and nothing of X0's upper half. Adding 1
gives `0x10000000`: N = 0, Z = 0, and the sum fits, so C = 0 and V = 0. -/
theorem adds_lsr_accepts :
    ExecRel (.addSubShifted .w32 .add true 3 1 0 .lsr 4) ⟨core0, memory⟩
      (.retired ⟨((core0.writeX .w64 3 0x10000000#64).setNZCV
        ⟨false, false, false, false⟩).setPC 0x1004#64, memory⟩) :=
  .adds ⟨core0, memory⟩ .w32 3 1 0 .lsr 4

/-- The mistake: a 32-bit write that keeps bits 63:32. X0 was `0xDEADBEEF_FFFFFFFF`; with
the upper half kept and the low half 0 it would be `0xDEADBEEF_00000000`. The rule gives
X0 = 0, so that outcome is not allowed. The flags and the PC of the wrong outcome are the
right ones; only X0 differs. -/
theorem adds_rejects_upper_kept :
    ¬ ExecRel (.addSubShifted .w32 .add true 0 0 1 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨((core0.writeX .w64 0 0xDEADBEEF00000000#64).setNZCV
        ⟨false, true, true, false⟩).setPC 0x1004#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.adds_inv)) (by decide)

/-- The mistake: the PC not advanced. The wrong outcome is `core1`, the right registers and
flags, with the PC still at `0x1000`. The rule gives PC = `0x1000 + 4` = `0x1004`. -/
theorem adds_rejects_pc_not_advanced :
    ¬ ExecRel (.addSubShifted .w32 .add true 0 0 1 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨core1.setPC 0x1000#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.pc) (Outcome.retired.inj h.adds_inv)) (by decide)

/-! ## SUBS and SUB -/

/-- `CMP W0, W1`, that is `SUBS WZR, W0, W1`, with W0 = `0xFFFFFFFF` and W1 = 1. The rule
adds W0, NOT W1 = `0xFFFFFFFE` and the carry-in 1: the whole-number sum is `0x1_FFFFFFFE`.
Its low 32 bits are the result `0xFFFFFFFE`, which is `-2` as a signed number: negative,
so N = 1, and not zero, so Z = 0. The result is not the sum, so C = 1. As signed numbers
the sum is `-1 + -2 + 1 = -2`, the same as the result, so V = 0. The destination is
register 31, the zero register, so no register changes. The PC moves from `0x5000` to
`0x5004`. -/
theorem cmp_accepts :
    ExecRel (.addSubShifted .w32 .sub true 31 0 1 .lsl 0) ⟨second0, memory⟩
      (.retired ⟨second1, memory⟩) :=
  .subs ⟨second0, memory⟩ .w32 31 0 1 .lsl 0

/-- `SUBS W3, W1, W2` with W1 = 1, W2 = 5 and X3 = `0xAAAAAAAA_55555555` before: a SUBS
that writes a register. The rule adds W1, NOT W2 = `0xFFFFFFFA` and the carry-in 1: the
whole-number sum is `0xFFFFFFFC`, which fits in 32 bits. So the result is `0xFFFFFFFC`,
which is `-4` as a signed number (`1 - 5`): N = 1, Z = 0. The result is the sum, so C = 0:
this subtraction borrows. As signed numbers the sum is `1 + -6 + 1 = -4`, the same as the
result, so V = 0. X3 becomes `0x00000000_FFFFFFFC`. Compare `cmp_accepts`, where there is
no borrow and C = 1. -/
theorem subs_accepts :
    ExecRel (.addSubShifted .w32 .sub true 3 1 2 .lsl 0)
      ⟨second0.writeX .w64 3 0xAAAAAAAA55555555#64, memory⟩
      (.retired ⟨(((second0.writeX .w64 3 0xAAAAAAAA55555555#64).writeX .w64 3
        0x00000000FFFFFFFC#64).setNZCV ⟨true, false, false, false⟩).setPC 0x5004#64, memory⟩) :=
  .subs ⟨second0.writeX .w64 3 0xAAAAAAAA55555555#64, memory⟩ .w32 3 1 2 .lsl 0

/-- The mistake: C as a borrow flag, the x86 convention. `0xFFFFFFFF - 1` does not borrow,
so a borrow flag would be 0. The wrong outcome has N=1 Z=0 C=0 V=0. The rule gives C = 1,
so that outcome is not allowed. -/
theorem cmp_rejects_borrow_carry :
    ¬ ExecRel (.addSubShifted .w32 .sub true 31 0 1 .lsl 0) ⟨second0, memory⟩
      (.retired ⟨(second0.setNZCV ⟨true, false, false, false⟩).setPC 0x5004#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.nzcv) (Outcome.retired.inj h.subs_inv)) (by decide)

/-- `SUB X0, X1, X0` with X1 = 1 and X0 = `0x00000000_FFFFFFFF`, at 64 bits. The rule adds
X1, NOT X0 = `0xFFFFFFFF_00000000` and the carry-in 1: `0xFFFFFFFF_00000002`. This is
`1 - 0xFFFFFFFF` modulo `2^64`. The flags stay. The PC moves from `0x5008` to `0x500C`. -/
theorem sub_accepts :
    ExecRel (.addSubShifted .w64 .sub false 0 1 0 .lsl 0) ⟨second2, memory⟩
      (.retired ⟨second3, memory⟩) :=
  .sub ⟨second2, memory⟩ .w64 0 1 0 .lsl 0

/-- `SUBS W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1: the same subtraction as in
`cmp_accepts`, with the same flags N=1 Z=0 C=1 V=0, but the result `0xFFFFFFFE` is written
to W0. X0 held `0xDEADBEEF_FFFFFFFF` and becomes `0x00000000_FFFFFFFE`. -/
theorem subs_accepts_rd :
    ExecRel (.addSubShifted .w32 .sub true 0 0 1 .lsl 0) ⟨second0, memory⟩
      (.retired ⟨((second0.writeX .w64 0 0xFFFFFFFE#64).setNZCV
        ⟨true, false, true, false⟩).setPC 0x5004#64, memory⟩) :=
  .subs ⟨second0, memory⟩ .w32 0 0 1 .lsl 0

/-- `SUBS W3, W0, W0, LSR #1` with W0 = `0xFFFFFFFF`: the second operand is `0xFFFFFFFF`
shifted right by 1, `0x7FFFFFFF`. The rule adds W0, NOT of it = `0x80000000` and the
carry-in 1: the whole-number sum is `0x1_80000000`. The result `0x80000000` is `-2^31` as a
signed number: N = 1, Z = 0. The result is not the sum, so C = 1 (no borrow). As signed
numbers the sum is `-1 + -2^31 + 1 = -2^31`, the same as the result, so V = 0. -/
theorem subs_lsr_accepts :
    ExecRel (.addSubShifted .w32 .sub true 3 0 0 .lsr 1) ⟨second0, memory⟩
      (.retired ⟨((second0.writeX .w64 3 0x80000000#64).setNZCV
        ⟨true, false, true, false⟩).setPC 0x5004#64, memory⟩) :=
  .subs ⟨second0, memory⟩ .w32 3 0 0 .lsr 1

/-- `SUB W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1, at 32 bits: W0 = `0xFFFFFFFE`. The
32-bit write clears bits 63:32 of X0, which held `0xDEADBEEF`. The flags stay all zero,
although the same subtraction as SUBS would set N and C. -/
theorem sub_w32_accepts :
    ExecRel (.addSubShifted .w32 .sub false 0 0 1 .lsl 0) ⟨second0, memory⟩
      (.retired ⟨(second0.writeX .w64 0 0xFFFFFFFE#64).setPC 0x5004#64, memory⟩) :=
  .sub ⟨second0, memory⟩ .w32 0 0 1 .lsl 0

/-- `SUB X3, X1, X0, ASR #4` with X1 = 1 and X0 = `0xFFFFFFFF_00000002`. The second operand
is X0 shifted right arithmetically by 4, `0xFFFFFFFF_F0000000`. NOT of it is
`0x00000000_0FFFFFFF`, and `1 + 0x0FFFFFFF + 1` is `0x10000001`. -/
theorem sub_asr_accepts :
    ExecRel (.addSubShifted .w64 .sub false 3 1 0 .asr 4) ⟨second3, memory⟩
      (.retired ⟨(second3.writeX .w64 3 0x10000001#64).setPC 0x5010#64, memory⟩) :=
  .sub ⟨second3, memory⟩ .w64 3 1 0 .asr 4

/-! ## ADD -/

/-- `ADD X0, X1, X2, LSL #3` with X1 = 1 and X2 = 5: `5` shifted left by 3 is `40`, and
`1 + 40 = 41 = 0x29`. The PC moves from `0x500C` to `0x5010`. -/
theorem add_lsl_accepts :
    ExecRel (.addSubShifted .w64 .add false 0 1 2 .lsl 3) ⟨second3, memory⟩
      (.retired ⟨second4, memory⟩) :=
  .add ⟨second3, memory⟩ .w64 0 1 2 .lsl 3

/-- `ADD X3, X1, X0, LSR #4` with X1 = 1 and X0 = `0xFFFFFFFF_00000002`. A logical shift
right by 4 moves every hex digit one place down, drops the lowest digit `2` and puts a zero
digit at the top: `0x0FFFFFFF_F0000000`. Adding 1 gives X3 = `0x0FFFFFFF_F0000001`. The PC
moves from `0x500C` to `0x5010`. -/
theorem add_lsr_accepts :
    ExecRel (.addSubShifted .w64 .add false 3 1 0 .lsr 4) ⟨second3, memory⟩
      (.retired ⟨(second3.writeX .w64 3 0x0FFFFFFFF0000001#64).setPC 0x5010#64, memory⟩) :=
  .add ⟨second3, memory⟩ .w64 3 1 0 .lsr 4

/-- `ADD X3, X1, X0, ASR #4` with the same values. An arithmetic shift right copies the
sign bit in at the top. Bit 63 of X0 is 1, so the top digit becomes `F`:
`0xFFFFFFFF_F0000000`. Adding 1 gives X3 = `0xFFFFFFFF_F0000001`. Compare
`add_lsr_accepts`: the two shifts differ in the top four bits only. -/
theorem add_asr_accepts :
    ExecRel (.addSubShifted .w64 .add false 3 1 0 .asr 4) ⟨second3, memory⟩
      (.retired ⟨(second3.writeX .w64 3 0xFFFFFFFFF0000001#64).setPC 0x5010#64, memory⟩) :=
  .add ⟨second3, memory⟩ .w64 3 1 0 .asr 4

/-- `ADD W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1, at 32 bits: W0 = 0, and the write
clears bits 63:32 of X0, which held `0xDEADBEEF`. The flags stay all zero: ADD does not
write them, although the same addition as ADDS sets Z and C (`adds_accepts`). -/
theorem add_w32_accepts :
    ExecRel (.addSubShifted .w32 .add false 0 0 1 .lsl 0) ⟨core0, memory⟩
      (.retired ⟨(core0.writeX .w64 0 0x0#64).setPC 0x1004#64, memory⟩) :=
  .add ⟨core0, memory⟩ .w32 0 0 1 .lsl 0

/-- `ADD X3, XZR, X1` with X1 = 1 and SP = `0x8000`: register 31 as the first operand is
the zero register, so X3 = `0 + 1` = 1, not `0x8001`. -/
theorem add_zr_accepts :
    ExecRel (.addSubShifted .w64 .add false 3 31 1 .lsl 0)
      ⟨second3.writeSP .w64 0x8000#64, memory⟩
      (.retired ⟨((second3.writeSP .w64 0x8000#64).writeX .w64 3 0x1#64).setPC 0x5010#64,
        memory⟩) :=
  .add ⟨second3.writeSP .w64 0x8000#64, memory⟩ .w64 3 31 1 .lsl 0

/-! ## CSEL

The state `second1` has X0 = `0xDEADBEEF_FFFFFFFF`, X1 = 1, X2 = 5, the flags N=1 Z=0 C=1
V=0 and the PC at `0x5004`. -/

/-- `CSEL W0, W0, W2, LE`. LE (`1101`) is `!(Z == 0 && N == V)`. Here N = 1 and V = 0, so
N and V differ and LE holds. W0 is written with W0 = `0xFFFFFFFF`, not with W2 = 5. The
32-bit write clears bits 63:32 of X0, which held `0xDEADBEEF`. The PC moves to `0x5008`. -/
theorem csel_holds_accepts :
    ExecRel (.condSelect .w32 .csel 0 0 2 0b1101#4) ⟨second1, memory⟩
      (.retired ⟨second2, memory⟩) :=
  .cselHolds .w32 0 0 2 (by decide)

/-- `CSEL W0, W0, W2, GT`. GT (`1100`) is `Z == 0 && N == V`. Here N = 1 and V = 0, so GT
does not hold. W0 is written with W2 = 5, and X0 becomes `0x00000000_00000005`. -/
theorem csel_else_accepts :
    ExecRel (.condSelect .w32 .csel 0 0 2 0b1100#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x5#64).setPC 0x5008#64, memory⟩) :=
  .cselElse .w32 0 0 2 (by decide)

/-- The mistake: the else branch although the condition holds. LE holds in `second1`, so
the rule for the else branch does not apply, and the rule that applies gives X0 =
`0xFFFFFFFF`. The outcome with X0 = 5 is not allowed. -/
theorem csel_rejects_wrong_branch :
    ¬ ExecRel (.condSelect .w32 .csel 0 0 2 0b1101#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x5#64).setPC 0x5008#64, memory⟩) :=
  fun h => h.csel_inv.elim
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- `CSEL W0, W1, W2, EQ` in `second1`. EQ (`0000`) is `Z == 1`. Here Z = 0, so EQ does
not hold and W0 is written with W2 = 5. -/
theorem csel_else_accepts_eq :
    ExecRel (.condSelect .w32 .csel 0 1 2 0b0000#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x5#64).setPC 0x5008#64, memory⟩) :=
  .cselElse .w32 0 1 2 (by decide)

/-- `CSEL W0, W1, W2, NV` in `second1`. The condition `1111` always holds: NV "exists only
to provide a valid disassembly of the 0b1111 encoding, otherwise its behavior is identical
to AL" (Arm ARM C1.2.4, Table C1-1, note b, p. C1-350). So W0 is written with W1 = 1. -/
theorem csel_holds_accepts_nv :
    ExecRel (.condSelect .w32 .csel 0 1 2 0b1111#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x1#64).setPC 0x5008#64, memory⟩) :=
  .cselHolds .w32 0 1 2 (by decide)

/-- The mistake: the then branch although the condition does not hold. GT does not hold in
`second1`, so the rule for the then branch does not apply, and the rule that applies gives
X0 = 5. The outcome `second2`, with W0 kept, is not allowed. -/
theorem csel_rejects_holds_branch :
    ¬ ExecRel (.condSelect .w32 .csel 0 0 2 0b1100#4) ⟨second1, memory⟩
      (.retired ⟨second2, memory⟩) :=
  fun h => h.csel_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))

/-! ## CSINV -/

/-- `CSINV W0, W1, W2, LE` in `second1`. LE holds (N = 1, V = 0), so W0 is written with
W1 = 1, and nothing is inverted. X0 becomes `0x00000000_00000001`. -/
theorem csinv_holds_accepts :
    ExecRel (.condSelect .w32 .csinv 0 1 2 0b1101#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x1#64).setPC 0x5008#64, memory⟩) :=
  .csinvHolds .w32 0 1 2 (by decide)

/-- `CSINV W0, W0, WZR, CC` in `core1`, where C = 1. CC (`0011`) is `C == 0`, so it does
not hold. W0 is written with NOT WZR: WZR reads as 0, and NOT of 0 at 32 bits is
`0xFFFFFFFF`. The PC moves from `0x1004` to `0x1008`. -/
theorem csinv_else_accepts :
    ExecRel (.condSelect .w32 .csinv 0 0 31 0b0011#4) ⟨core1, memory⟩
      (.retired ⟨core2, memory⟩) :=
  .csinvElse .w32 0 0 31 (by decide)

/-- `CSINV W0, W1, W2, GT` in `second1`. GT does not hold (N = 1, V = 0), so W0 is written
with NOT W2. W2 = 5 = `0x00000005`, and NOT of it at 32 bits is `0xFFFFFFFA`. The inversion
is at 32 bits and the write then clears bits 63:32, so X0 is `0x00000000_FFFFFFFA`, not
`0xFFFFFFFF_FFFFFFFA`. -/
theorem csinv_else_accepts_rm :
    ExecRel (.condSelect .w32 .csinv 0 1 2 0b1100#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0xFFFFFFFA#64).setPC 0x5008#64, memory⟩) :=
  .csinvElse .w32 0 1 2 (by decide)

/-- `CSINV W0, W1, W2, EQ` in `second1`. EQ does not hold (Z = 0), so W0 is written with
NOT W2 = `0xFFFFFFFA`. -/
theorem csinv_else_accepts_eq :
    ExecRel (.condSelect .w32 .csinv 0 1 2 0b0000#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0xFFFFFFFA#64).setPC 0x5008#64, memory⟩) :=
  .csinvElse .w32 0 1 2 (by decide)

/-- `CSINV W0, W1, W2, NV` in `second1`. The condition `1111` always holds
(`csel_holds_accepts_nv`), so W0 is written with W1 = 1. -/
theorem csinv_holds_accepts_nv :
    ExecRel (.condSelect .w32 .csinv 0 1 2 0b1111#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x1#64).setPC 0x5008#64, memory⟩) :=
  .csinvHolds .w32 0 1 2 (by decide)

/-- `CSINV W0, W0, WZR, CC` in `core1` with SP = `0x8000`: register 31 as the second
operand is the zero register, so W0 = NOT 0 = `0xFFFFFFFF`, not NOT of the stack pointer,
which would be `0xFFFF7FFF`. -/
theorem csinv_zr_accepts_sp :
    ExecRel (.condSelect .w32 .csinv 0 0 31 0b0011#4) ⟨core1.writeSP .w64 0x8000#64, memory⟩
      (.retired ⟨((core1.writeSP .w64 0x8000#64).writeX .w64 0 0xFFFFFFFF#64).setPC
        0x1008#64, memory⟩) :=
  .csinvElse .w32 0 0 31 (by decide)

/-- The mistake: the else branch although the condition holds. LE holds in `second1`, so
the rule that applies gives X0 = W1 = 1. The outcome with X0 = NOT W2 = `0xFFFFFFFA` is not
allowed. -/
theorem csinv_rejects_else_branch :
    ¬ ExecRel (.condSelect .w32 .csinv 0 1 2 0b1101#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0xFFFFFFFA#64).setPC 0x5008#64, memory⟩) :=
  fun h => h.csinv_inv.elim
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- The mistake: `NOT` left out, with three different registers. GT does not hold in
`second1`, so the rule that applies gives W0 = NOT W2 = `0xFFFFFFFA`. Without the `NOT`, W0
would be W2 = 5. That outcome is not allowed; it is also not what taking W1 = 1 would
give. -/
theorem csinv_rejects_not_left_out_rm :
    ¬ ExecRel (.condSelect .w32 .csinv 0 1 2 0b1100#4) ⟨second1, memory⟩
      (.retired ⟨(second1.writeX .w64 0 0x5#64).setPC 0x5008#64, memory⟩) :=
  fun h => h.csinv_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))

/-- The mistake: `NOT` left out, CSINV treated as CSEL. CC does not hold in `core1`, so
the rule that applies gives W0 = NOT WZR = `0xFFFFFFFF`. Without the `NOT`, W0 would be
WZR = 0. The outcome with X0 = 0 is not allowed. In `core1` W0 is 0 as well, so this
outcome is also what taking W0 would give; `csinv_rejects_not_left_out_rm` separates the
two. -/
theorem csinv_rejects_not_left_out :
    ¬ ExecRel (.condSelect .w32 .csinv 0 0 31 0b0011#4) ⟨core1, memory⟩
      (.retired ⟨(core1.writeX .w64 0 0x0#64).setPC 0x1008#64, memory⟩) :=
  fun h => h.csinv_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj e.2)) (by decide))

/-! ## B.cond

The state `branch0 flags` has X0 = `0xDEADBEEF_FFFFFFFF`, X1 = 1, X30 = `0x4000`, SP =
`0x8000`, the flags `flags` and the PC at `0x1004`. The instruction `.bCond 0b1011#4 4#19`
is `B.LT` with `imm19 = 4`, the word `5400008b`: its offset is `4 * 4 = 16`, so its target
from `0x1004` is `0x1014`. -/

/-- `B.LT` with N = 1 and V = 0. LT (`1011`) is `N != V`, so it holds and the branch is
taken: the PC moves from `0x1004` to `0x1004 + 16 = 0x1014`. Nothing else changes. -/
theorem blt_taken_accepts :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 (by decide)

/-- `B.LT` with N = 0, Z = 0, C = 1 and V = 1: N and V differ the other way round, and LT
holds as well. These are the flags of a compare whose subtraction overflows, such as
`-2^31` with 1: `0x80000000 + 0xFFFFFFFE + 1` is `0x1_7FFFFFFF`, so the result
`0x7FFFFFFF` is positive, with a carry out, and it is not the signed difference
`-2^31 - 1`. Still the first number is the smaller one. The PC moves to `0x1014`. -/
theorem blt_taken_accepts_v :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨false, false, true, true⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, true, true⟩).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 (by decide)

/-- `B.LT` with N = 0 and V = 0: N and V are equal, so LT does not hold and the branch is
not taken. The PC moves from `0x1004` to `0x1008`, the next instruction. -/
theorem blt_not_taken_accepts :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨false, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, false, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  .bCondNotTaken 4#19 (by decide)

/-- `B.LT` with N = 1 and V = 1: N and V are equal again, so LT does not hold, although N
is set. LT is `N != V`, not `N == 1`. The PC moves to `0x1008`. -/
theorem blt_not_taken_accepts_nv :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, true⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, true⟩).setPC 0x1008#64, branchMemory⟩) :=
  .bCondNotTaken 4#19 (by decide)

/-- The mistake: a branch that is never taken. LT holds with N = 1 and V = 0, so the rule
for the branch that is not taken does not apply, and the rule that applies gives PC =
`0x1014`. The outcome with PC = `0x1008` is not allowed. -/
theorem blt_taken_rejects_fallthrough :
    ¬ ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- The mistake: the offset added to the address of the next instruction. The branch is at
`0x1004` and the next instruction at `0x1008`; `0x1008 + 16` is `0x1018`. The rule adds the
offset to the address of the branch itself and gives `0x1014`. -/
theorem blt_taken_rejects_next_base :
    ¬ ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1018#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- `B.LT` with N = 1 and V = 0 at `0x00000001_00001004`, an address above `2^32`. The
branch is taken, and the target is `0x00000001_00001004 + 16 = 0x00000001_00001014`: the
addition is on all 64 bits of the PC. -/
theorem blt_taken_accepts_far :
    ExecRel (.bCond 0b1011#4 4#19)
      ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x0000000100001004#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x0000000100001014#64,
        branchMemory⟩) :=
  .bCondTaken 4#19 (by decide)

/-- The mistake: the target cut to 32 bits. The low half of `0x00000001_00001014` is
`0x1014`, with bit 32 of the PC lost. The rule gives `0x00000001_00001014`. -/
theorem blt_taken_rejects_truncated :
    ¬ ExecRel (.bCond 0b1011#4 4#19)
      ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x0000000100001004#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- The mistake: a branch that is always taken. LT does not hold with N = 0 and V = 0, so
the rule for the taken branch does not apply, and the rule that applies gives PC =
`0x1008`. The outcome with PC = `0x1014` is not allowed. -/
theorem blt_not_taken_rejects_target :
    ¬ ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨false, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))

/-- `B.EQ` with `imm19 = 0x7FFFF`, the word `54ffffe0`, at `0x1008` with N = 0, Z = 1, C = 1
and V = 0, the flags of a compare of two equal numbers. EQ (`0000`) is `Z == 1`, so the
branch is taken. `0x7FFFF` is `-1` as a signed 19-bit number, so the
offset is `-4` and the PC moves back from `0x1008` to `0x1004`. -/
theorem beq_backward_accepts :
    ExecRel (.bCond 0b0000#4 0x7FFFF#19)
      ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1004#64, branchMemory⟩) :=
  .bCondTaken 0x7FFFF#19 (by decide)

/-- The mistake: the offset extended with zeros, not with the sign bit. `imm19` with two
zero bits appended is `0x1FFFFC`; taken as a positive number it gives the target
`0x1008 + 0x1FFFFC = 0x201004`. The rule gives `0x1004`. -/
theorem beq_backward_rejects_zero_extended :
    ¬ ExecRel (.bCond 0b0000#4 0x7FFFF#19)
      ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x201004#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- The mistake: `imm19` taken as a number of bytes, not multiplied by 4. The target would
be `0x1008 - 1 = 0x1007`. The rule gives `0x1008 - 4 = 0x1004`. -/
theorem beq_backward_rejects_not_scaled :
    ¬ ExecRel (.bCond 0b0000#4 0x7FFFF#19)
      ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1007#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd e.1 (by decide))

/-- `B.LE` with `imm19 = 0x7FFEE`, the word `54fffdcd`, with N = 0, Z = 1, C = 1 and V = 0:
the flags of a compare of two equal numbers (`x + NOT x + 1` is `2^32`: the result is 0,
with a carry out). LE (`1101`) is `!(Z == 0 && N == V)`; Z is 1, so LE holds and the branch
is taken. `0x7FFEE` is `-18` as a signed 19-bit number, so the
offset is `-72 = -0x48` and the PC moves from `0x1004` to `0x1004 - 0x48 = 0xFBC`. -/
theorem ble_taken_accepts_z :
    ExecRel (.bCond 0b1101#4 0x7FFEE#19) ⟨branch0 ⟨false, true, true, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0xFBC#64, branchMemory⟩) :=
  .bCondTaken 0x7FFEE#19 (by decide)

/-- `B.LT` on the same flags, N = 0, Z = 1, C = 1 and V = 0: N and V are equal, so LT does
not hold and the branch is not taken. With `ble_taken_accepts_z` this tells LE from LT:
after a compare of two equal numbers LE branches and LT does not. -/
theorem blt_not_taken_accepts_z :
    ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨false, true, true, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  .bCondNotTaken 4#19 (by decide)

/-- `B.LE` with `imm19 = 4` and N = 1, Z = 0, C = 0, V = 0, the flags of a compare such as 3
with 5. LE (`1101`) is `!(Z == 0 && N == V)`; N and V differ, so LE holds although Z is 0,
and the branch is taken: the PC moves from `0x1004` to `0x1004 + 16 = 0x1014`. With
`ble_taken_accepts_z` this tells LE from a test of Z alone. -/
theorem ble_taken_accepts_lt :
    ExecRel (.bCond 0b1101#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 (by decide)

/-- `B.GT` with `imm19 = 4` on the flags of a compare of two equal numbers, N = 0, Z = 1,
C = 1 and V = 0. GT (`1100`) is `Z == 0 && N == V`; Z is 1, so GT does not hold and the
branch is not taken: the PC moves from `0x1004` to `0x1008`. GE (`N == V`) holds on these
flags, so this tells GT from GE. -/
theorem bgt_not_taken_accepts_z :
    ExecRel (.bCond 0b1100#4 4#19) ⟨branch0 ⟨false, true, true, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  .bCondNotTaken 4#19 (by decide)

/-- The mistake: GT read as GE, the test of Z left out. GE holds after a compare of two
equal numbers and would take the branch to `0x1014`. GT does not hold, so the rule for the
taken branch does not apply, and the rule that applies gives PC = `0x1008`. -/
theorem bgt_not_taken_rejects_target :
    ¬ ExecRel (.bCond 0b1100#4 4#19) ⟨branch0 ⟨false, true, true, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, true, true, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim (fun e => absurd e.1 (by decide))
    (fun e => absurd (congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))

/-- `B.AL` with `imm19 = 4`, whatever the flags: AL (`1110`) always holds, so the branch is
taken and the PC moves from `0x1004` to `0x1014`. -/
theorem bal_taken_accepts (flags : NZCV) :
    ExecRel (.bCond 0b1110#4 4#19) ⟨branch0 flags, branchMemory⟩
      (.retired ⟨(branch0 flags).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 rfl

/-- The condition `1111` with `imm19 = 4`, whatever the flags: it always holds too. NV
"exists only to provide a valid disassembly of the 0b1111 encoding, otherwise its behavior
is identical to AL" (Arm ARM C1.2.4, Table C1-1, note b, p. C1-350). The PC moves to
`0x1014`. -/
theorem bnv_taken_accepts (flags : NZCV) :
    ExecRel (.bCond 0b1111#4 4#19) ⟨branch0 flags, branchMemory⟩
      (.retired ⟨(branch0 flags).setPC 0x1014#64, branchMemory⟩) :=
  .bCondTaken 4#19 rfl

/-- The mistake: `1110` read as a condition that can fail. `B.AL` never goes on to the next
instruction, whatever the flags: the outcome with PC = `0x1008` is not allowed. -/
theorem bal_rejects_fallthrough (flags : NZCV) :
    ¬ ExecRel (.bCond 0b1110#4 4#19) ⟨branch0 flags, branchMemory⟩
      (.retired ⟨(branch0 flags).setPC 0x1008#64, branchMemory⟩) :=
  fun h => h.bCond_inv.elim (fun e => absurd (show (0x1008#64 : BitVec 64) = 0x1014#64 from
      congrArg (·.core.pc) (Outcome.retired.inj e.2)) (by decide))
    (fun e => absurd (show true = false from e.1) (by decide))

/-- Whatever state the taken `B.LT` retires with, it differs from the state before in the
PC alone. X0, X1 and X30 are read back as the 64-bit values they had, the whole register
file is the one before, the stack pointer is still `0x8000`, the flags are still N=1 Z=0
C=0 V=0, and the memory is the same. The PC is `0x1014`. -/
theorem blt_taken_pc_only {next : MState}
    (h : ExecRel (.bCond 0b1011#4 4#19) ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired next)) :
    next.core.pc = 0x1014#64 ∧ next.core.readX .w64 0 = 0xDEADBEEFFFFFFFFF#64 ∧
      next.core.readX .w64 1 = 0x1#64 ∧ next.core.readX .w64 30 = 0x4000#64 ∧
      next.core.regs = (branch0 ⟨true, false, false, false⟩).regs ∧
      next.core.readSP .w64 = 0x8000#64 ∧ next.core.nzcv = ⟨true, false, false, false⟩ ∧
      next.memory = branchMemory :=
  h.bCond_inv.elim (fun e => Outcome.retired.inj e.2 ▸
      ⟨by decide, by decide, by decide, by decide, rfl, by decide, by decide, rfl⟩)
    (fun e => absurd e.1 (by decide))

/-! ## ORR

The state `orr0` has X0 = `0xDEADBEEF_FFFFFFFF`, X1 = `0xF0F0F0F0_00FF00FF`, X2 =
`0x0F0F0F0F_0000FFFF`, X3 = `0xAAAAAAAA_55555555`, SP = `0x8000`, the flags N=1 Z=0 C=1 V=1
and the PC at `0x1014`. The state `orrShift0` has X1 = `0x00000000_00000100`, X2 =
`0xC0000000_80000005`, all else zero, and the PC at `0x1014`. -/

/-- `ORR X3, X1, X2` in `orr0`. Upper half: `0xF0F0F0F0 OR 0x0F0F0F0F`, where every bit is
set in exactly one operand, is `0xFFFFFFFF`. Lower half: `0x00FF00FF OR 0x0000FFFF` is
`0x00FFFFFF`. So X3 = `0xFFFFFFFF_00FFFFFF`, and nothing is left of its old value. The
flags stay. The PC moves from `0x1014` to `0x1018`. -/
theorem orr_accepts :
    ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xFFFFFFFF00FFFFFF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w64 3 1 2 .lsl 0

/-- The mistake: AND in the place of OR. In the upper half no bit is set in both operands,
and in the lower half `0x00FF00FF AND 0x0000FFFF` is `0x000000FF`: X3 would be
`0x00000000_000000FF`. The rule gives `0xFFFFFFFF_00FFFFFF`. -/
theorem orr_rejects_and :
    ¬ ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0x00000000000000FF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 3) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- The mistake: exclusive OR in the place of OR. The two differ where both operands have
a bit, here in `0x000000FF`: X3 would be `0xFFFFFFFF_00FFFF00`. The rule gives
`0xFFFFFFFF_00FFFFFF`. -/
theorem orr_rejects_eor :
    ¬ ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xFFFFFFFF00FFFF00#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 3) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR W3, W1, W2` in `orr0`: the 32-bit form reads the lower halves only,
`0x00FF00FF OR 0x0000FFFF = 0x00FFFFFF`, and the 32-bit write clears bits 63:32 of X3,
which held `0xAAAAAAAA`. So X3 = `0x00000000_00FFFFFF`. -/
theorem orr_w32_accepts :
    ExecRel (.logicalShifted .w32 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0x0000000000FFFFFF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w32 3 1 2 .lsl 0

/-- The mistake: a 32-bit write that keeps bits 63:32. X3 would be `0xAAAAAAAA_00FFFFFF`.
The rule gives `0x00000000_00FFFFFF`. -/
theorem orr_w32_rejects_upper_kept :
    ¬ ExecRel (.logicalShifted .w32 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xAAAAAAAA00FFFFFF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 3) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR X0, X1, X2, LSL #4` in `orrShift0`. X2 = `0xC0000000_80000005` shifted left by 4
moves every hex digit one place up and drops the top digit `C`: `0x00000008_00000050`. With
X1 = `0x100`, X0 = `0x00000008_00000150`. -/
theorem orr_lsl_accepts :
    ExecRel (.logicalShifted .w64 .orr 0 1 2 .lsl 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0000000800000150#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w64 0 1 2 .lsl 4

/-- The mistake: the shift left out. Without it X0 would be X1 OR X2 =
`0xC0000000_80000105`. The rule gives `0x00000008_00000150`. -/
theorem orr_lsl_rejects_unshifted :
    ¬ ExecRel (.logicalShifted .w64 .orr 0 1 2 .lsl 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0xC000000080000105#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR X0, X1, X2, LSL #36` in `orrShift0`, an amount above 31, which only the 64-bit
form has. Bits 2 and 0 of X2 go to bits 38 and 36, and bits 63, 62 and 31 are shifted out:
`0x00000050_00000000`. With X1 = `0x100`, X0 = `0x00000050_00000100`. With the amount cut
to its low five bits, `LSL #4`, it would be `0x00000008_00000150` (`orr_lsl_accepts`). -/
theorem orr_lsl_accepts_36 :
    ExecRel (.logicalShifted .w64 .orr 0 1 2 .lsl 36) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0000005000000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w64 0 1 2 .lsl 36

/-- `ORR X0, X1, X2, ROR #3` in `orrShift0`. X2 has bits 63, 62, 31, 2 and 0 set. A
rotation to the right by 3 moves bit `i` to bit `i - 3`, and bits 2 and 0 come back in at
bits 63 and 61: the bits 63, 61, 60, 59 and 28, which is `0xB8000000_10000000`. With X1 =
`0x100`, X0 = `0xB8000000_10000100`. Add/subtract has no such instruction; for ORR the
shift field `11` is ROR. -/
theorem orr_ror_accepts :
    ExecRel (.logicalShifted .w64 .orr 0 1 2 .ror 3) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0xB800000010000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w64 0 1 2 .ror 3

/-- The mistake: a shift to the right in the place of the rotation. The bits 2 and 0 of X2
would be lost and not come back at the top: X0 would be `0x18000000_10000100`. The rule
gives `0xB8000000_10000100`. -/
theorem orr_ror_rejects_lsr :
    ¬ ExecRel (.logicalShifted .w64 .orr 0 1 2 .ror 3) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x1800000010000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR X0, X1, X2, ASR #4` in `orrShift0`. X2 has bits 63, 62, 31, 2 and 0 set. Shifted
right by 4, bits 63, 62 and 31 go to bits 59, 58 and 27, bits 2 and 0 are lost, and the
sign bit, bit 63, is copied into bits 63:60: the bits 63 to 58 and 27, which is
`0xFC000000_08000000`. With X1 = `0x100`, X0 = `0xFC000000_08000100`. -/
theorem orr_asr_accepts :
    ExecRel (.logicalShifted .w64 .orr 0 1 2 .asr 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0xFC00000008000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w64 0 1 2 .asr 4

/-- The mistake: zeros shifted in at the top, a logical shift in the place of the
arithmetic one. X0 would be `0x0C000000_08000100`. The rule gives `0xFC000000_08000100`. -/
theorem orr_asr_rejects_lsr :
    ¬ ExecRel (.logicalShifted .w64 .orr 0 1 2 .asr 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0C00000008000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR W0, W1, W2, ASR #4` in `orrShift0`, the word `2a821020`. The shift is on the
32-bit value W2 = `0x80000005`, bits 31, 2 and 0, and the sign bit is bit 31: bit 31 goes
to bit 27, bits 2 and 0 are lost, and bit 31 is copied into bits 31:28, which is
`0xF8000000`. With W1 = `0x100` the result is `0xF8000100`, and the 32-bit write extends it
with zeros: X0 = `0x00000000_F8000100`. -/
theorem orr_asr_w32_accepts :
    ExecRel (.logicalShifted .w32 .orr 0 1 2 .asr 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x00000000F8000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w32 0 1 2 .asr 4

/-- The mistake: a logical shift in the place of the arithmetic one, at 32 bits. Without
the copies of bit 31, X0 would be `0x00000000_08000100`. The rule gives
`0x00000000_F8000100`. -/
theorem orr_asr_w32_rejects_lsr :
    ¬ ExecRel (.logicalShifted .w32 .orr 0 1 2 .asr 4) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0000000008000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR W0, W1, W2, ROR #3` in `orrShift0`. The rotation is within the 32-bit value W2 =
`0x80000005`, bits 31, 2 and 0: bit 31 goes to bit 28, and bits 2 and 0 come back in at
bits 31 and 29, which is `0xB0000000`. With W1 = `0x100` the result is `0xB0000100`, with
bit 31 set, and the 32-bit write extends it with zeros: X0 = `0x00000000_B0000100`. A
rotation of the 64-bit X2, cut to 32 bits afterwards, would give `0x10000100`
(`orr_ror_accepts` has the 64-bit rotation). -/
theorem orr_ror_w32_accepts :
    ExecRel (.logicalShifted .w32 .orr 0 1 2 .ror 3) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x00000000B0000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w32 0 1 2 .ror 3

/-- The mistake: a 32-bit result with bit 31 set written with copies of that bit in bits
63:32. X0 would be `0xFFFFFFFF_B0000100`. The rule gives `0x00000000_B0000100`. -/
theorem orr_ror_w32_rejects_sign_extended :
    ¬ ExecRel (.logicalShifted .w32 .orr 0 1 2 .ror 3) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0xFFFFFFFFB0000100#64).setPC 0x1018#64,
        branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR W0, W1, W2, LSR #31` in `orrShift0`, with the largest 32-bit amount. The shift is
on the 32-bit value W2 = `0x80000005`: shifted right by 31 it is 1, bit 31 alone. With W1 =
`0x100`, X0 = `0x00000000_00000101`. A shift of the 64-bit X2 would bring bits 63 and 62
down into the low half and give `0x80000101`. -/
theorem orr_lsr_w32_accepts :
    ExecRel (.logicalShifted .w32 .orr 0 1 2 .lsr 31) ⟨orrShift0, branchMemory⟩
      (.retired ⟨(orrShift0.writeX .w64 0 0x0000000000000101#64).setPC 0x1018#64,
        branchMemory⟩) :=
  .orr ⟨orrShift0, branchMemory⟩ .w32 0 1 2 .lsr 31

/-- `ORR WZR, W1, W2` in `orr0`: the destination is register 31, the zero register, so no
register changes, and the stack pointer keeps `0x8000`. Only the PC moves, to `0x1018`. -/
theorem orr_zr_dest_accepts :
    ExecRel (.logicalShifted .w32 .orr 31 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨orr0.setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w32 31 1 2 .lsl 0

/-- `MOV W0, W1`, that is `ORR W0, WZR, W1`, the word `2a0103e0`, in `orr0`. Register 31 as
the first operand is the zero register, so W0 = `0 OR W1` = `0x00FF00FF`, and the 32-bit
write clears bits 63:32 of X0, which held `0xDEADBEEF`: X0 = `0x00000000_00FF00FF`. The
upper half of X1, `0xF0F0F0F0`, is not copied. -/
theorem mov_w_accepts :
    ExecRel (.logicalShifted .w32 .orr 0 31 1 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 0 0x0000000000FF00FF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w32 0 31 1 .lsl 0

/-- The mistake: register 31 read as the stack pointer. SP is `0x8000`, and
`0x00008000 OR 0x00FF00FF` is `0x00FF80FF`. The rule reads the zero register and gives
`0x00FF00FF`. -/
theorem mov_w_rejects_sp :
    ¬ ExecRel (.logicalShifted .w32 .orr 0 31 1 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 0 0x0000000000FF80FF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 0) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `ORR X3, X1, XZR` in `orr0`: register 31 as the second operand is the zero register
too, so X3 = `X1 OR 0` = `0xF0F0F0F0_00FF00FF`, a copy of X1. -/
theorem orr_zr_rm_accepts :
    ExecRel (.logicalShifted .w64 .orr 3 1 31 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xF0F0F0F000FF00FF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w64 3 1 31 .lsl 0

/-- The mistake: register 31 as the second operand read as the stack pointer. SP is
`0x8000`, and `0x00FF00FF OR 0x00008000` is `0x00FF80FF`: X3 would be
`0xF0F0F0F0_00FF80FF`. The rule gives `0xF0F0F0F0_00FF00FF`. -/
theorem orr_zr_rm_rejects_sp :
    ¬ ExecRel (.logicalShifted .w64 .orr 3 1 31 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 3 0xF0F0F0F000FF80FF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.readX .w64 3) (Outcome.retired.inj h.orr_inv)) (by decide)

/-- `MOV X1, X0`, that is `ORR X1, XZR, X0`, the word `aa0003e1`, in `orr0`: at 64 bits all
of X0 is copied, X1 = `0xDEADBEEF_FFFFFFFF`. -/
theorem mov_x_accepts :
    ExecRel (.logicalShifted .w64 .orr 1 31 0 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 1 0xDEADBEEFFFFFFFFF#64).setPC 0x1018#64, branchMemory⟩) :=
  .orr ⟨orr0, branchMemory⟩ .w64 1 31 0 .lsl 0

/-- Whatever state the `ORR X3, X1, X2` in `orr0` retires with, the flags are those before
it, N=1 Z=0 C=1 V=1: ORR does not write them. -/
theorem orr_keeps_flags {next : MState}
    (h : ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired next)) : next.core.nzcv = ⟨true, false, true, true⟩ :=
  congrArg (·.core.nzcv) (Outcome.retired.inj h.orr_inv)

/-- The mistake: ORR treated as an instruction that sets the flags from its result, as
ANDS does. The result `0xFFFFFFFF_00FFFFFF` is negative and not zero, which would give
N=1 Z=0 C=0 V=0. The rule leaves the flags at N=1 Z=0 C=1 V=1. The register and the PC of
the wrong outcome are the right ones; only the flags differ. -/
theorem orr_rejects_flags_written :
    ¬ ExecRel (.logicalShifted .w64 .orr 3 1 2 .lsl 0) ⟨orr0, branchMemory⟩
      (.retired ⟨((orr0.writeX .w64 3 0xFFFFFFFF00FFFFFF#64).setNZCV
        ⟨true, false, false, false⟩).setPC 0x1018#64, branchMemory⟩) :=
  fun h => absurd (congrArg (·.core.nzcv) (Outcome.retired.inj h.orr_inv)) (by decide)

/-! ## A whole step

The memory is `memory` of `Silmaril.Machine.AArch64.Step.Examples.Defs`. The facts about it
are those of `Silmaril.Machine.AArch64.Step.Examples.Thms`. -/

/-- PC = `0x1002`, inside the code and not a multiple of 4: the fetch fails, and the rule
`fetchFails` gives `fetchFault`. The four bytes from `0x1002` are mapped and may be
executed, so the cause is the alignment alone. -/
theorem step_accepts_misaligned : Step ⟨core0.setPC 0x1002#64, memory⟩ .fetchFault :=
  .fetchFails (fetch_eq_none_of_misaligned (by decide))

/-- PC = `0x2000`: aligned, in a region that may be read and written, at bytes that are a
RET. The region may not be executed, so the fetch fails, and the rule `fetchFails` gives
`fetchFault`. -/
theorem step_accepts_not_executable : Step ⟨core0.setPC 0x2000#64, memory⟩ .fetchFault :=
  .fetchFails (fetch_eq_none_of_not_executable (by decide))

/-- PC = `0x100C`: the word `00000000` is fetched, and `decode` gives `none` for it. The
rule `decodeRejects` gives `unsupported` with that word. -/
theorem step_accepts_undecoded :
    Step ⟨core0.setPC 0x100C#64, memory⟩ (.unsupported 0x00000000#32) :=
  .decodeRejects fetch_100C (by decide)

/-- PC = `0xFFFFFFFFFFFFFFFC`, the last instruction address: the word fetched there is a
RET, which does decode. The rule `lastAddress` gives `unsupported` with that word; it does
not ask whether the word decodes. -/
theorem step_accepts_last_address :
    Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, memory⟩ (.unsupported 0xd65f03c0#32) :=
  .lastAddress fetch_last rfl

/-- The first step of the saturating addition. The word at `0x1000` is `0x2b010000`, it
decodes to `ADDS W0, W0, W1`, and `0x1000` is not the last instruction address. So the rule
`executes` gives what `ExecRel` allows for that instruction in `core0`, which is
`adds_accepts`: W0 = 0, the flags N=0 Z=1 C=1 V=0, and the PC at `0x1004`. -/
theorem step_accepts_adds : Step ⟨core0, memory⟩ (.retired ⟨core1, memory⟩) :=
  .executes fetch_1000 decode_2b010000 (by decide) adds_accepts

/-- The second step. The word at `0x1004` is `0x5a9f3000`, `CSINV W0, W0, WZR, CC`. The
rule `executes` gives what `ExecRel` allows for it in `core1`, which is
`csinv_else_accepts`: W0 = `0xFFFFFFFF` and the PC at `0x1008`. -/
theorem step_accepts_csinv : Step ⟨core1, memory⟩ (.retired ⟨core2, memory⟩) :=
  .executes fetch_1004 decode_5a9f3000 (by decide) csinv_else_accepts

/-- The third step. The word at `0x1008` is `0xd65f03c0`, `RET`. The rule `executes` gives
what `ExecRel` allows for it in `core2`, which is `ret_accepts`: the PC becomes X30 =
`0x4000`, and nothing else changes. -/
theorem step_accepts_ret : Step ⟨core2, memory⟩ (.retired ⟨core2.setPC 0x4000#64, memory⟩) :=
  .executes fetch_1008 decode_d65f03c0 (by decide) ret_accepts

/-- The mistake: the alignment check left out. The four bytes from `0x1002` are mapped and
may be executed: `01 2b 00 30`, the word `0x30002b01`, which `decode` does not decode. A
model without the check would end in `unsupported` with that word. At a misaligned PC the
fetch fails, and the rules then allow `fetchFault` only. So `unsupported` is not allowed
there, with any word. -/
theorem step_rejects_unsupported_misaligned (word : BitVec 32) :
    ¬ Step ⟨core0.setPC 0x1002#64, memory⟩ (.unsupported word) :=
  fun h => Outcome.noConfusion
    (Step.eq_fetchFault_of_fetch_none (fetch_eq_none_of_misaligned (by decide)) h)

/-- The mistake: the guard at the last instruction address left out. The word there is a
RET, and a model without the guard would execute it and retire. At `lastInstrAddress` the
rules allow `unsupported` only. So no outcome that retires is allowed there, with any next
state. -/
theorem step_rejects_retired_last_address (next : MState) :
    ¬ Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, memory⟩ (.retired next) :=
  fun h => Outcome.noConfusion (Step.eq_unsupported_of_last_address fetch_last rfl h)

/-- The mistake: `unsupported` with a word that was not fetched. The word at `0x100C` is
`00000000`. `0xd65f03c0` is the RET in the four bytes before it, at `0x1008`. The rules
allow `unsupported` with the fetched word only. -/
theorem step_rejects_other_word :
    ¬ Step ⟨core0.setPC 0x100C#64, memory⟩ (.unsupported 0xd65f03c0#32) :=
  fun h => absurd
    (Outcome.unsupported.inj (Step.eq_unsupported_of_decode_none fetch_100C (by decide) h))
    (by decide)

/-- The mistake: a fault where an instruction is executed. At `0x1000` a word is fetched,
and it decodes to ADDS. So the outcome is one that `ExecRel` allows for ADDS, and that is
the outcome of the rule `adds`, which ends in `retired`. `fetchFault` is not allowed. -/
theorem step_rejects_fetchFault_adds : ¬ Step ⟨core0, memory⟩ .fetchFault :=
  fun h => Outcome.noConfusion
    (Step.execRel_of_fetch_decode fetch_1000 decode_2b010000 (by decide) h).adds_inv

/-- The mistake: an instruction executed that is not the one at the PC. The state is at
`0x1000`, where the word is ADDS. The wrong outcome is what the RET at `0x1008` would give
in this state: the PC at X30 = `0x4000`, and nothing else changed. The rules give the
outcome of ADDS, with the PC at `0x1004`. -/
theorem step_rejects_ret_at_adds :
    ¬ Step ⟨core0, memory⟩ (.retired ⟨core0.setPC 0x4000#64, memory⟩) :=
  fun h => absurd (congrArg (·.core.pc) (Outcome.retired.inj
    (Step.execRel_of_retired fetch_1000 decode_2b010000 h).adds_inv)) (by decide)

/-- Whatever state a step from `core0` retires with, bits 63:32 of X0 are zero in it. The
word at `0x1000` is the 32-bit `ADDS W0, W0, W1`, and X0 held `0xDEADBEEF_FFFFFFFF` before.
This is `Step.addSub_w32_high` on the fixture word. -/
theorem step_adds_clears_upper {next : MState} (h : Step ⟨core0, memory⟩ (.retired next)) :
    (next.core.readX .w64 0#5).extractLsb' 32 32 = 0#32 :=
  Step.addSub_w32_high fetch_1000 decode_2b010000 h

/-- Whatever state a step from `second0` retires with, the registers, the stack pointer and
the memory are those before the step. The word at `0x5000` is `CMP W0, W1`, a SUBS with
register 31 as the destination. The flags and the PC are not in the statement: they do
change (`cmp_accepts`). This is `Step.addSub_zr_dest` on the fixture word. -/
theorem step_cmp_writes_nothing {next : MState} (h : Step ⟨second0, memory⟩ (.retired next)) :
    next.core.regs = second0.regs ∧ next.core.sp = second0.sp ∧ next.memory = memory :=
  Step.addSub_zr_dest fetch_5000 decode_6b01001f h

/-- Whatever state a step from `core1` retires with, W0 is `0xFFFFFFFF` in it. The word at
`0x1004` is `CSINV W0, W0, WZR, CC`, and CC does not hold in `core1`, where C = 1. NOT of
the zero register at 32 bits is all ones. This is `Step.csinv_zr_else` on the fixture
word. -/
theorem step_csinv_all_ones {next : MState} (h : Step ⟨core1, memory⟩ (.retired next)) :
    next.core.readX .w32 0#5 = 0xFFFFFFFF#32 :=
  Step.csinv_zr_else fetch_1004 decode_5a9f3000 (by decide) (by decide) h

/-! ### The compare, and the only outcome of the ADDS -/

/-- The first step of the second run. The word at `0x5000` is `0x6b01001f`, `CMP W0, W1`.
The rule `executes` gives what `ExecRel` allows for it in `second0`, which is
`cmp_accepts`: the flags N=1 Z=0 C=1 V=0, the PC at `0x5004`, and no register changed. So
`step_cmp_writes_nothing` below is about a step that does retire. -/
theorem step_accepts_cmp : Step ⟨second0, memory⟩ (.retired ⟨second1, memory⟩) :=
  .executes fetch_5000 decode_6b01001f (by decide) cmp_accepts

/-- Every outcome the rules allow for a step from `core0` is the one of
`step_accepts_adds`. This excludes an outcome that is wrong in any part: a register, a
flag, the PC, the memory, or the kind of outcome. -/
theorem step_adds_only {o : Outcome} (h : Step ⟨core0, memory⟩ o) :
    o = .retired ⟨core1, memory⟩ :=
  (Step.execRel_of_fetch_decode fetch_1000 decode_2b010000 (by decide) h).adds_inv

/-- The mistake: `decodeRejects` without its premise that the word does not decode. The
word at `0x1000` is `0x2b010000`, and it does decode, to ADDS. So `unsupported` with that
word is not allowed there. -/
theorem step_rejects_unsupported_adds :
    ¬ Step ⟨core0, memory⟩ (.unsupported 0x2b010000#32) :=
  fun h => Outcome.noConfusion
    (Step.execRel_of_fetch_decode fetch_1000 decode_2b010000 (by decide) h).adds_inv

/-- The mistake: `lastAddress` without its premise that the word was fetched. At the last
instruction address the word is the RET `0xd65f03c0`; `unsupported` with another word,
here `00000000`, is not allowed. -/
theorem step_rejects_other_word_last_address :
    ¬ Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, memory⟩ (.unsupported 0x00000000#32) :=
  fun h => absurd
    (Outcome.unsupported.inj (Step.eq_unsupported_of_last_address fetch_last rfl h))
    (by decide)

/-! ### A word that does not decode and is not zero -/

/-- The word at `0x1000` of `rejectedWordMemory` is `0xd65f03c1`. -/
theorem fetch_rejectedWord : fetch rejectedWordMemory 0x1000#64 = some 0xd65f03c1#32 := by
  simp only [aarch64_image]
  decide

/-- Every mapped byte of `rejectedWordMemory` has a value. -/
theorem rejectedWordMemory_wellFormed : rejectedWordMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- PC = `0x1000` in `rejectedWordMemory`: the word `0xd65f03c1` is fetched and `decode`
gives `none` for it. The rule `decodeRejects` gives `unsupported` with that word. In
`step_accepts_undecoded` the word is `00000000`; here it is not zero. -/
theorem step_accepts_undecoded_nonzero :
    Step ⟨core0, rejectedWordMemory⟩ (.unsupported 0xd65f03c1#32) :=
  .decodeRejects fetch_rejectedWord decode_d65f03c1

/-- The mistake: `unsupported` with a fixed word in the place of the fetched one. The word
fetched is `0xd65f03c1`, so `unsupported` with `00000000` is not allowed. -/
theorem step_rejects_zero_word :
    ¬ Step ⟨core0, rejectedWordMemory⟩ (.unsupported 0x00000000#32) :=
  fun h => absurd (Outcome.unsupported.inj
    (Step.eq_unsupported_of_decode_none fetch_rejectedWord decode_d65f03c1 h)) (by decide)

/-! ### An instruction that does not branch, at the last instruction address -/

/-- The word at the last instruction address of `lastAddsMemory` is `0x2b010000`. -/
theorem fetch_lastAdds :
    fetch lastAddsMemory 0xFFFFFFFFFFFFFFFC#64 = some 0x2b010000#32 := by
  simp only [aarch64_image]
  decide

/-- Every mapped byte of `lastAddsMemory` has a value. -/
theorem lastAddsMemory_wellFormed : lastAddsMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- PC = `0xFFFFFFFFFFFFFFFC` in `lastAddsMemory`: the word there is ADDS, which does not
branch. After it `PC + 4` would pass the top of the address space, where Arm's PC "becomes
UNKNOWN" (Arm ARM D7.2.1, p. D7-7640). The rule `lastAddress` gives `unsupported` with the
word. This is the case the guard is for; `step_accepts_last_address` has a RET there. -/
theorem step_accepts_adds_last_address :
    Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, lastAddsMemory⟩ (.unsupported 0x2b010000#32) :=
  .lastAddress fetch_lastAdds rfl

/-- The mistake: the guard at the last instruction address for RET only. The ADDS there
must not retire, with any next state; a model that executed it would retire with PC 0. -/
theorem step_rejects_retired_adds_last_address (next : MState) :
    ¬ Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, lastAddsMemory⟩ (.retired next) :=
  fun h => Outcome.noConfusion (Step.eq_unsupported_of_last_address fetch_lastAdds rfl h)

/-! ### A failed fetch at the last instruction address -/

/-- In `emptyMemory` the fetch at the last instruction address fails: no region is there. -/
theorem fetch_empty_last : fetch emptyMemory 0xFFFFFFFFFFFFFFFC#64 = none := by
  simp only [aarch64_image]
  decide

/-- PC = `0xFFFFFFFFFFFFFFFC` in `emptyMemory`: the fetch fails, and the rule `fetchFails`
gives `fetchFault`. The last instruction address changes nothing about a failed fetch. -/
theorem step_accepts_unmapped_last_address :
    Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, emptyMemory⟩ .fetchFault :=
  .fetchFails fetch_empty_last

/-- The mistake: the guard at the last instruction address tested before the fetch. No
word is fetched there in `emptyMemory`, so `unsupported` is not allowed, with any word. -/
theorem step_rejects_unsupported_unmapped_last_address (word : BitVec 32) :
    ¬ Step ⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, emptyMemory⟩ (.unsupported word) :=
  fun h => Outcome.noConfusion (Step.eq_fetchFault_of_fetch_none fetch_empty_last h)

/-! ### B.cond and ORR

The memory is `branchMemory` of `Silmaril.Machine.AArch64.Rel.Examples.Defs`: the word
`5400008b`, `B.LT` with `imm19 = 4`, at `0x1004`, and the word `2a0103e0`, `MOV W0, W1`, at
`0x1014`. -/

/-- The bytes `8b 00 00 54` at `0x1004` of `branchMemory` are the word `0x5400008b`. -/
theorem fetch_branch_1004 : fetch branchMemory 0x1004#64 = some 0x5400008b#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `e0 03 01 2a` at `0x1014` of `branchMemory` are the word `0x2a0103e0`. -/
theorem fetch_branch_1014 : fetch branchMemory 0x1014#64 = some 0x2a0103e0#32 := by
  simp only [aarch64_image]
  decide

/-- Every mapped byte of `branchMemory` has a value. -/
theorem branchMemory_wellFormed : branchMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- A step at the `B.LT` with N = 1 and V = 0. The word at `0x1004` is `0x5400008b`, it
decodes to `B.LT` with `imm19 = 4`, and `0x1004` is not the last instruction address. So
the rule `executes` gives what `ExecRel` allows for it, which is `blt_taken_accepts`: the
PC at `0x1014`, where the `MOV W0, W1` is. -/
theorem step_accepts_blt_taken :
    Step ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  .executes fetch_branch_1004 decode_5400008b (by decide) blt_taken_accepts

/-- A step at the same word with N = 0 and V = 0: the branch is not taken
(`blt_not_taken_accepts`), and the PC is at `0x1008`. -/
theorem step_accepts_blt_not_taken :
    Step ⟨branch0 ⟨false, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, false, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  .executes fetch_branch_1004 decode_5400008b (by decide) blt_not_taken_accepts

/-- A step at the `MOV W0, W1` in `orr0`. The word at `0x1014` is `0x2a0103e0`, and it
decodes to ORR with register 31 as the first operand. The rule `executes` gives what
`ExecRel` allows for it, which is `mov_w_accepts`: X0 = `0x00000000_00FF00FF` and the PC at
`0x1018`. -/
theorem step_accepts_mov :
    Step ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 0 0x0000000000FF00FF#64).setPC 0x1018#64, branchMemory⟩) :=
  .executes fetch_branch_1014 decode_2a0103e0 (by decide) mov_w_accepts

/-- The mistake: a branch that is never taken, for a whole step. With N = 1 and V = 0 the
step at `0x1004` must not go on to `0x1008` (`blt_taken_rejects_fallthrough`). -/
theorem step_rejects_blt_fallthrough :
    ¬ Step ⟨branch0 ⟨true, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨true, false, false, false⟩).setPC 0x1008#64, branchMemory⟩) :=
  fun h => blt_taken_rejects_fallthrough
    (Step.execRel_of_retired fetch_branch_1004 decode_5400008b h)

/-- The mistake: a branch that is always taken, for a whole step. With N = 0 and V = 0 the
step at `0x1004` must not go to `0x1014` (`blt_not_taken_rejects_target`). -/
theorem step_rejects_blt_target :
    ¬ Step ⟨branch0 ⟨false, false, false, false⟩, branchMemory⟩
      (.retired ⟨(branch0 ⟨false, false, false, false⟩).setPC 0x1014#64, branchMemory⟩) :=
  fun h => blt_not_taken_rejects_target
    (Step.execRel_of_retired fetch_branch_1004 decode_5400008b h)

/-- The mistake: the word `0x5400008b` taken for one that the model does not decode. It
does decode, to B.cond, and both rules for B.cond end in `retired`. So `unsupported` with
that word is not allowed, whatever the flags. -/
theorem step_rejects_unsupported_blt (flags : NZCV) :
    ¬ Step ⟨branch0 flags, branchMemory⟩ (.unsupported 0x5400008b#32) :=
  fun h => (Step.execRel_of_fetch_decode fetch_branch_1004 decode_5400008b
    (show (0x1004#64 : BitVec 64) ≠ lastInstrAddress by decide) h).bCond_inv.elim
    (fun e => Outcome.noConfusion e.2) (fun e => Outcome.noConfusion e.2)

/-- The mistake: register 31 read as the stack pointer, for a whole step. The step at the
`MOV W0, W1` must not give X0 = `0x00FF80FF` (`mov_w_rejects_sp`). -/
theorem step_rejects_mov_sp :
    ¬ Step ⟨orr0, branchMemory⟩
      (.retired ⟨(orr0.writeX .w64 0 0x0000000000FF80FF#64).setPC 0x1018#64, branchMemory⟩) :=
  fun h => mov_w_rejects_sp (Step.execRel_of_retired fetch_branch_1014 decode_2a0103e0 h)

/-- Whatever state a step at the `B.LT` retires with, and whatever the flags, it is the
state before with the PC set, and the memory is the same: no register, no flag and no byte
is written. This is `Step.bCond_pc_only` on the fixture word. -/
theorem step_blt_pc_only (flags : NZCV) {next : MState}
    (h : Step ⟨branch0 flags, branchMemory⟩ (.retired next)) :
    next.core = (branch0 flags).setPC next.core.pc ∧ next.memory = branchMemory :=
  Step.bCond_pc_only fetch_branch_1004 decode_5400008b h

/-- Whatever state a step from `orr0` retires with, bits 63:32 of X0 are zero in it. The
word at `0x1014` is the 32-bit `MOV W0, W1`, and X0 held `0xDEADBEEF_FFFFFFFF` before. This
is `Step.logicalShifted_w32_high` on the fixture word. -/
theorem step_mov_clears_upper {next : MState} (h : Step ⟨orr0, branchMemory⟩ (.retired next)) :
    (next.core.readX .w64 0#5).extractLsb' 32 32 = 0#32 :=
  Step.logicalShifted_w32_high fetch_branch_1014 decode_2a0103e0 h

end Silmaril.Machine.AArch64.Rel.Examples
