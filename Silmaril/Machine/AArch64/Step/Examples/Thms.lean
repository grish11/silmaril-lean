module

public import Silmaril.Machine.AArch64.Step.Examples.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms

/-!
# AArch64 step: worked examples

Steps of the example machine of `Silmaril.Machine.AArch64.Step.Examples.Defs`, with the
expected states worked out by hand. They are evidence for `fetch`, `Instr.exec` and
`MState.step`. The examples from "The second memory" on use `loadMemory` and `loadCore` of
that module, and the last sections also `stackMemory` and the three memories of one word;
the others use `memory`.

* **A run of three instructions.** `fetch_1000`, `fetch_1004`, `fetch_1008`: the three
  words. `step_adds`, `step_csinv`, `step_ret`: the three steps of the saturating addition
  `0xFFFFFFFF + 1`, which ends with W0 = `0xFFFFFFFF` and the PC at the return address.
  `core1_x0`, `core2_x0`: X0 after the first and the second step, as 64-bit values.
* **A second run.** `fetch_5000` to `fetch_500C`, then `step_cmp`, `step_csel`, `step_sub`,
  `step_add_shifted`: a compare into the zero register, a select whose condition holds, a
  64-bit subtraction, and an addition with a shifted operand. `second4_x0`: X0 at the end.
* **Fetch faults.** `step_misaligned`, `step_not_executable`, `step_unmapped`.
* **Execute needs no read permission.** `fetch_3000`, `step_execute_only`,
  `load_execute_only`.
* **No claim.** `fetch_100C`, `step_undecodable`, `fetch_last`, `step_last_address`.
* **RET.** `step_ret_misaligned`, `step_after_ret_misaligned`: a RET to a misaligned
  address retires, and the step after it is the fetch fault. `exec_ret_zr`: RET with
  register 31 reads the zero register, so the PC becomes 0.
* **B.cond.** `branchOffset_forward`, `branchOffset_backward`, `branchOffset_largest`,
  `branchOffset_smallest`: the offset for four values of `imm19`. `exec_blt_taken`,
  `exec_blt_not_taken`, `exec_beq_backward`: a branch that is taken, one that is not, and
  one to a lower address.
* **ORR.** `exec_orr_x`, `exec_orr_ror`, `exec_mov_w`: a 64-bit OR of two registers, one
  with a rotated operand, and the alias MOV at 32 bits.
* **The second memory.** `loadMemory_wellFormed`; `fetch_load_1000` to `fetch_load_1030`,
  its thirteen words.
* **LDRB.** `step_ldrb_offset`, `step_ldrb_pre`, `step_ldrb_post`: the three forms, with
  the same base and, for the last two, the same offset. `step_ldrb_sp`,
  `step_ldrb_sp_post`: the stack pointer as the base, read and written back.
  `step_ldrb_sp_misaligned`, `step_ldrb_sp_after_post`, `step_ldrb_sp_misaligned_unmapped`:
  a misaligned stack pointer as the base gives `unsupported`, also where the load would
  fail. `step_ldrb_offset_sp_misaligned`, `step_ldrb_zr`: a misaligned stack pointer does
  not matter for a load from another base. `step_ldrb_sp_unmapped`,
  `step_ldrb_not_readable`, `step_ldrb_zr_not_readable`, `step_ldrb_zr_unmapped`,
  `step_ldrb_pre_unmapped`: loads that fail give `dataFault`, into register 31 too.
  `step_ldrb_post_last_byte`: with the base that makes the pre-index load fail, the
  post-index load succeeds. `step_ldrb_overlap_unsupported`: the word with writeback whose
  base is its target is not decoded.
* **CBZ and CBNZ.** `step_cbz_taken`, `step_cbz_taken_upper`, `step_cbz_not_taken`,
  `step_cbnz_taken`, `step_cbnz_not_taken`, `step_cbnz_not_taken_upper`: both
  instructions, taken and not taken, and a register that is zero in its low half only.
* **MOVZ and NOP.** `step_movz`, `step_nop`, `step_hint_unsupported`.
* **More loads on the second memory.** `step_ldrb_read_only`, `step_ldrb_from_code`: a
  load from a region that may not be written, and from the code. `step_ldrb_sp_low`,
  `step_ldrb_sp_post_misaligned`: the stack pointer at another multiple of 16, and the
  post-index form with a misaligned one.
* **The third memory.** `stackMemory_wellFormed`; `fetch_stack_1000`, `fetch_stack_1004`,
  `fetch_stack_1008`, `fetch_stack_3000`. `step_ldrb_sp_pre`, `step_ldrb_sp_pre_misaligned`:
  the pre-index form with the stack pointer as the base, aligned and not.
  `step_ldrb_sp_odd_offset`, `step_ldrb_sp_odd_misaligned`: the guard is about the stack
  pointer, not about the address that is read. `step_ldrb_execute_only`: a load from bytes
  that may be executed and not read is a `dataFault`.
* **Far targets and wrapping.** `exec_cbz_far`, `exec_cbz_largest_backward`,
  `exec_cbnz_largest_forward`, `exec_cbz_wraps`: branch offsets that are not small, the
  two extreme ones, and a target that wraps below zero. `exec_movz_x_shifted`: the 64-bit
  MOVZ with `hw = 1`. `exec_ldrb_pre_wraps`: the address of a load wraps below zero.
* **The last instruction address.** `fetch_lastLdrb`, `fetch_lastLdrbSp`, `fetch_lastCbz`;
  `step_ldrb_last_address`, `step_ldrb_sp_last_address`,
  `step_ldrb_sp_last_address_misaligned`, `step_cbz_last_address`: a load that would
  fault, a load from a misaligned stack pointer and a CBZ that would be taken are all
  `unsupported` there. `exec_ldrb_last_address_faults`, `exec_cbz_last_address_taken`: what
  `Instr.exec` gives for the first and the last, which is not the outcome of the step.

The memory `memory` holds no B.cond and no ORR, so the examples for these two are about
`Instr.exec` on the example states, not about a whole step. Whole steps over these words
are in `Silmaril.Machine.AArch64.Rel.Examples.Thms`, on a memory that holds them.

Every fact is checked by the kernel. A fact about the memory is proved by the recipe of
`Silmaril.Machine.AArch64.Memory.Image.Thms`, `simp only [aarch64_image]` then `decide`. A
step that faults or is `unsupported` is proved by the general statement for its cause,
applied to such a fact. A step that retires is rewritten with
`MState.step_of_fetch_decode` and then holds by `rfl`. A step that loads needs one more
rewrite, because `rfl` does not evaluate a read of the memory: the equation for LDRB under
a hypothesis about the load (`Instr.exec_ldrb_offset_of_load` and the others of
`Silmaril.Machine.AArch64.Step.Thms`), where the hypothesis is a fact about the memory,
proved by the recipe. An `Outcome` holds a register file, which is a function, so equality
of outcomes is not decided by `decide`.

A fault is only evidence for the cause it names if no other cause is present. So the
misaligned PC points into mapped, executable code; the PC without execute permission is
aligned, in a readable region, and at a RET; the PC outside every region is aligned and at
stored bytes that are a RET; and each is proved from the statement for its cause.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64.Step.Examples

/-! ## A run of three instructions: `sat_add_u32` -/

/-- The bytes `00 00 01 2b` at `0x1000` are the word `0x2b010000`, `ADDS W0, W0, W1`. -/
theorem fetch_1000 : fetch memory 0x1000#64 = some 0x2b010000#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `00 30 9f 5a` at `0x1004` are `0x5a9f3000`, `CSINV W0, W0, WZR, CC`. -/
theorem fetch_1004 : fetch memory 0x1004#64 = some 0x5a9f3000#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `c0 03 5f d6` at `0x1008` are `0xd65f03c0`, `RET`. -/
theorem fetch_1008 : fetch memory 0x1008#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- `ADDS W0, W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1: W0 becomes 0, the flags become
N=0 Z=1 C=1 V=0, and the PC moves from `0x1000` to `0x1004`. -/
theorem step_adds : (⟨core0, memory⟩ : MState).step = .retired ⟨core1, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1000 decode_2b010000 (by decide) nofun]
  rfl

/-- `CSINV W0, W0, WZR, CC` with C = 1: the condition CC (C = 0) does not hold, so W0
becomes NOT WZR = `0xFFFFFFFF`. The flags stay, and the PC moves to `0x1008`. -/
theorem step_csinv : (⟨core1, memory⟩ : MState).step = .retired ⟨core2, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1004 decode_5a9f3000 (by decide) nofun]
  rfl

/-- `RET`: the PC becomes X30 = `0x4000`. Nothing else changes. -/
theorem step_ret :
    (⟨core2, memory⟩ : MState).step = .retired ⟨core2.setPC 0x4000#64, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1008 decode_d65f03c0 (by decide) nofun]
  rfl

/-- After the 32-bit ADDS, all of X0 is zero: the write of W0 cleared bits 63:32, which
held `0xDEADBEEF` before. -/
theorem core1_x0 : core1.readX .w64 0 = 0x0#64 := by decide

/-- After the 32-bit CSINV, X0 is `0xFFFFFFFF` with bits 63:32 zero. -/
theorem core2_x0 : core2.readX .w64 0 = 0xFFFFFFFF#64 := by decide

/-! ## A second run: compare, select, subtract, add with a shift -/

/-- `1f 00 01 6b` at `0x5000` is `0x6b01001f`, `CMP W0, W1`. -/
theorem fetch_5000 : fetch memory 0x5000#64 = some 0x6b01001f#32 := by
  simp only [aarch64_image]
  decide

/-- `00 d0 82 1a` at `0x5004` is `0x1a82d000`, `CSEL W0, W0, W2, LE`. -/
theorem fetch_5004 : fetch memory 0x5004#64 = some 0x1a82d000#32 := by
  simp only [aarch64_image]
  decide

/-- `20 00 00 cb` at `0x5008` is `0xcb000020`, `SUB X0, X1, X0`. -/
theorem fetch_5008 : fetch memory 0x5008#64 = some 0xcb000020#32 := by
  simp only [aarch64_image]
  decide

/-- `20 0c 02 8b` at `0x500C` is `0x8b020c20`, `ADD X0, X1, X2, LSL #3`. -/
theorem fetch_500C : fetch memory 0x500C#64 = some 0x8b020c20#32 := by
  simp only [aarch64_image]
  decide

/-- `CMP W0, W1` with W0 = `0xFFFFFFFF` and W1 = 1: only the flags change, to N=1 Z=0 C=1
V=0. The carry is set because the subtraction does not borrow. The result goes to the zero
register, so X0 keeps all 64 bits. -/
theorem step_cmp : (⟨second0, memory⟩ : MState).step = .retired ⟨second1, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_5000 decode_6b01001f (by decide) nofun]
  rfl

/-- `CSEL W0, W0, W2, LE` after that compare: LE holds, so W0 is written with W0. -/
theorem step_csel : (⟨second1, memory⟩ : MState).step = .retired ⟨second2, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_5004 decode_1a82d000 (by decide) nofun]
  rfl

/-- `SUB X0, X1, X0`, a 64-bit subtraction that wraps: `1 - 0xFFFFFFFF`. The flags stay. -/
theorem step_sub : (⟨second2, memory⟩ : MState).step = .retired ⟨second3, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_5008 decode_cb000020 (by decide) nofun]
  rfl

/-- `ADD X0, X1, X2, LSL #3`: X2 = 5 is shifted left by 3 before the addition. -/
theorem step_add_shifted :
    (⟨second3, memory⟩ : MState).step = .retired ⟨second4, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_500C decode_8b020c20 (by decide) nofun]
  rfl

/-- X0 at the end of the second run is 41. -/
theorem second4_x0 : second4.readX .w64 0 = 0x29#64 := by decide

/-! ## Fetch faults -/

/-- PC = `0x1002`, inside the code but not a multiple of 4: `fetchFault`. The four bytes
from `0x1002` are mapped and executable, so the cause is the alignment alone. -/
theorem step_misaligned : (⟨core0.setPC 0x1002#64, memory⟩ : MState).step = .fetchFault :=
  MState.step_fetchFault_of_misaligned (by decide)

/-- PC = `0x2000`: aligned, in a region that is readable and writable, and the bytes there
are a RET. The region is not executable: `fetchFault`. -/
theorem step_not_executable :
    (⟨core0.setPC 0x2000#64, memory⟩ : MState).step = .fetchFault :=
  MState.step_fetchFault_of_not_executable (by decide)

/-- PC = `0x9000`: aligned, and the image holds a RET there, but no region covers the
address: `fetchFault`. -/
theorem step_unmapped : (⟨core0.setPC 0x9000#64, memory⟩ : MState).step = .fetchFault :=
  MState.step_fetchFault_of_not_executable (by decide)

/-! ## Execute needs no read permission -/

/-- The word at `0x3000`, which may be executed and not read, is fetched: a RET. -/
theorem fetch_3000 : fetch memory 0x3000#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- PC = `0x3000`, a word that may be executed and not read: the RET there is fetched and
retires, with the PC at X30 = `0x4000`. A fetch needs execute permission, not read
permission. -/
theorem step_execute_only :
    (⟨core0.setPC 0x3000#64, memory⟩ : MState).step =
      .retired ⟨core0.setPC 0x4000#64, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_3000 decode_d65f03c0 (by decide) nofun]
  rfl

/-- The same four bytes cannot be read as data: a load at `0x3000` fails. -/
theorem load_execute_only : load memory 0x3000#64 4 = none := by
  simp only [aarch64_image]
  decide

/-! ## No claim -/

/-- The word at `0x100C` is `00000000`. -/
theorem fetch_100C : fetch memory 0x100C#64 = some 0x00000000#32 := by
  simp only [aarch64_image]
  decide

/-- The word at the last aligned address is a RET. -/
theorem fetch_last : fetch memory 0xFFFFFFFFFFFFFFFC#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- PC = `0x100C`: the word `00000000` is fetched and is not decoded by the model. The
outcome is `unsupported` with that word. -/
theorem step_undecodable :
    (⟨core0.setPC 0x100C#64, memory⟩ : MState).step = .unsupported 0x00000000#32 :=
  MState.step_unsupported_of_decode_none fetch_100C (by decide)

/-- PC = `0xFFFFFFFFFFFFFFFC`, the last aligned address: the RET there is fetched and does
decode, and the outcome is still `unsupported` with its word. After an instruction at this
address, `PC + 4` overflows and Arm's PC "becomes UNKNOWN" (Arm ARM D7.2.1, p. D7-7640);
the model makes no claim for any instruction there. -/
theorem step_last_address :
    (⟨core0.setPC 0xFFFFFFFFFFFFFFFC#64, memory⟩ : MState).step =
      .unsupported 0xd65f03c0#32 :=
  MState.step_unsupported_of_last_address fetch_last rfl

/-! ## RET -/

/-- A RET with X30 = `0x1002`, an address that is not a multiple of 4: the RET retires and
the PC is `0x1002`. The target is not checked at the RET. -/
theorem step_ret_misaligned :
    (⟨core2.writeX .w64 30 0x1002#64, memory⟩ : MState).step =
      .retired ⟨(core2.writeX .w64 30 0x1002#64).setPC 0x1002#64, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1008 decode_d65f03c0 (by decide) nofun]
  rfl

/-- The step after that RET gives `fetchFault`: the PC Alignment exception is "on that
instruction", the one at the misaligned PC (R_SJLDM, Arm ARM D1.4.10.1, p. D1-7258). -/
theorem step_after_ret_misaligned :
    (⟨(core2.writeX .w64 30 0x1002#64).setPC 0x1002#64, memory⟩ : MState).step =
      .fetchFault :=
  MState.step_fetchFault_of_misaligned (by decide)

/-- RET with register 31 reads the zero register, not the stack pointer: the PC becomes 0,
whatever SP holds. -/
theorem exec_ret_zr (m : MState) :
    (Instr.ret 31#5).exec m = .retired ⟨m.core.setPC 0#64, m.memory⟩ := rfl

/-! ## B.cond -/

/-- `imm19 = 4`: the offset is `4 * 4 = 16`. -/
theorem branchOffset_forward : branchOffset 4#19 = 0x10#64 := by decide

/-- `imm19 = 0x7FFFF`, all nineteen bits set, is `-1` as a signed number: the offset is
`-4`, which on 64 bits is `0xFFFFFFFF_FFFFFFFC`. The sign bit of `imm19` is copied into
bits 63:21. -/
theorem branchOffset_backward : branchOffset 0x7FFFF#19 = 0xFFFFFFFFFFFFFFFC#64 := by decide

/-- `imm19 = 0x3FFFF`, the largest positive value, `2^18 - 1`: the offset is
`2^20 - 4 = 0xFFFFC`, the largest forward branch. -/
theorem branchOffset_largest : branchOffset 0x3FFFF#19 = 0xFFFFC#64 := by decide

/-- `imm19 = 0x40000`, the sign bit alone, is `-2^18`: the offset is `-2^20`, which on 64
bits is `0xFFFFFFFF_FFF00000`, the largest backward branch. -/
theorem branchOffset_smallest : branchOffset 0x40000#19 = 0xFFFFFFFFFFF00000#64 := by decide

/-- `B.LT` with `imm19 = 4` in `second1`, where N = 1 and V = 0: LT is `N != V`, so the
branch is taken. The PC moves from `0x5004` to `0x5004 + 16 = 0x5014`. Nothing else
changes. -/
theorem exec_blt_taken :
    (Instr.bCond 0b1011#4 4#19).exec ⟨second1, memory⟩ =
      .retired ⟨second1.setPC 0x5014#64, memory⟩ := rfl

/-- The same `B.LT` in `core1`, where N = 0 and V = 0: LT does not hold, so the branch is
not taken. The PC moves from `0x1004` to `0x1008`, the next instruction. -/
theorem exec_blt_not_taken :
    (Instr.bCond 0b1011#4 4#19).exec ⟨core1, memory⟩ =
      .retired ⟨core1.setPC 0x1008#64, memory⟩ := rfl

/-- `B.EQ` with `imm19 = 0x7FFFF` in `core1`, where Z = 1: the branch is taken, with the
offset `-4`. The PC moves from `0x1004` back to `0x1000`: the offset is added to the
address of the branch itself, and the sum wraps on 64 bits. -/
theorem exec_beq_backward :
    (Instr.bCond 0b0000#4 0x7FFFF#19).exec ⟨core1, memory⟩ =
      .retired ⟨core1.setPC 0x1000#64, memory⟩ := rfl

/-! ## ORR -/

/-- `ORR X3, X1, X2` with X1 = `0xF0F0F0F0_00FF00FF` and X2 = `0x0F0F0F0F_0000FFFF`. In the
upper half every bit is set in exactly one operand: `0xFFFFFFFF`. In the lower half,
`0x00FF00FF OR 0x0000FFFF` is `0x00FFFFFF`. So X3 = `0xFFFFFFFF_00FFFFFF`. The flags stay,
and the PC moves from `0x5000` to `0x5004`. -/
theorem exec_orr_x :
    (Instr.logicalShifted .w64 .orr 3 1 2 .lsl 0).exec
        ⟨(second0.writeX .w64 1 0xF0F0F0F000FF00FF#64).writeX .w64 2 0x0F0F0F0F0000FFFF#64,
          memory⟩ =
      .retired ⟨(((second0.writeX .w64 1 0xF0F0F0F000FF00FF#64).writeX .w64 2
        0x0F0F0F0F0000FFFF#64).writeX .w64 3 0xFFFFFFFF00FFFFFF#64).setPC 0x5004#64,
        memory⟩ := rfl

/-- `ORR X3, X1, X2, ROR #3` in `second0`, where X1 = 1 and X2 = 5 = `0b101`. A rotation
to the right by 3 takes the three low bits `101` to bits 63:61 and leaves nothing below:
`0xA0000000_00000000`. With X1 = 1, X3 = `0xA0000000_00000001`. A shift to the right
would lose the three bits and give 1. -/
theorem exec_orr_ror :
    (Instr.logicalShifted .w64 .orr 3 1 2 .ror 3).exec ⟨second0, memory⟩ =
      .retired ⟨(second0.writeX .w64 3 0xA000000000000001#64).setPC 0x5004#64, memory⟩ := rfl

/-- `MOV W0, W1`, that is `ORR W0, WZR, W1`, in `second0` with SP = `0x8000` and X1 =
`0xF0F0F0F0_00FF00FF` written first; X0 holds `0xDEADBEEF_FFFFFFFF`. Register 31 as the
first operand is the zero register, so W0 = `0 OR 0x00FF00FF`, and the 32-bit write clears
bits 63:32 of X0: X0 = `0x00000000_00FF00FF`. Reading the stack pointer for register 31
would give `0x00008000 OR 0x00FF00FF = 0x00FF80FF`. A 64-bit move would copy the upper half
of X1 too and give `0xF0F0F0F0_00FF00FF`. The PC moves from `0x5000` to `0x5004`. -/
theorem exec_mov_w :
    (Instr.logicalShifted .w32 .orr 0 31 1 .lsl 0).exec
        ⟨(second0.writeSP .w64 0x8000#64).writeX .w64 1 0xF0F0F0F000FF00FF#64, memory⟩ =
      .retired ⟨(((second0.writeSP .w64 0x8000#64).writeX .w64 1 0xF0F0F0F000FF00FF#64).writeX
        .w64 0 0x0000000000FF00FF#64).setPC 0x5004#64, memory⟩ := rfl

/-! ## The second memory -/

/-- Every mapped byte of `loadMemory` has a value, and its regions do not overlap. -/
theorem loadMemory_wellFormed : loadMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- `01 00 40 39` at `0x1000` of `loadMemory` is `0x39400001`, `LDRB W1, [X0]`. -/
theorem fetch_load_1000 : fetch loadMemory 0x1000#64 = some 0x39400001#32 := by
  simp only [aarch64_image]
  decide

/-- `22 1c 40 38` at `0x1004` is `0x38401c22`, `LDRB W2, [X1, #1]!`. -/
theorem fetch_load_1004 : fetch loadMemory 0x1004#64 = some 0x38401c22#32 := by
  simp only [aarch64_image]
  decide

/-- `22 14 40 38` at `0x1008` is `0x38401422`, `LDRB W2, [X1], #1`. -/
theorem fetch_load_1008 : fetch loadMemory 0x1008#64 = some 0x38401422#32 := by
  simp only [aarch64_image]
  decide

/-- `e0 03 40 39` at `0x100c` is `0x394003e0`, `LDRB W0, [SP]`. -/
theorem fetch_load_100c : fetch loadMemory 0x100c#64 = some 0x394003e0#32 := by
  simp only [aarch64_image]
  decide

/-- `e0 17 40 38` at `0x1010` is `0x384017e0`, `LDRB W0, [SP], #1`. -/
theorem fetch_load_1010 : fetch loadMemory 0x1010#64 = some 0x384017e0#32 := by
  simp only [aarch64_image]
  decide

/-- `e0 03 60 39` at `0x1014` is `0x396003e0`, `LDRB W0, [SP, #2048]`. -/
theorem fetch_load_1014 : fetch loadMemory 0x1014#64 = some 0x396003e0#32 := by
  simp only [aarch64_image]
  decide

/-- `1f 00 40 39` at `0x1018` is `0x3940001f`, `LDRB WZR, [X0]`. -/
theorem fetch_load_1018 : fetch loadMemory 0x1018#64 = some 0x3940001f#32 := by
  simp only [aarch64_image]
  decide

/-- `c1 00 00 34` at `0x101c` is `0x340000c1`, `CBZ W1` to the address 24 bytes on. -/
theorem fetch_load_101c : fetch loadMemory 0x101c#64 = some 0x340000c1#32 := by
  simp only [aarch64_image]
  decide

/-- `e2 ff ff 35` at `0x1020` is `0x35ffffe2`, `CBNZ W2` to the address 4 bytes back. -/
theorem fetch_load_1020 : fetch loadMemory 0x1020#64 = some 0x35ffffe2#32 := by
  simp only [aarch64_image]
  decide

/-- `21 00 b0 52` at `0x1024` is `0x52b00021`, `MOVZ W1, #0x8001, LSL #16`. -/
theorem fetch_load_1024 : fetch loadMemory 0x1024#64 = some 0x52b00021#32 := by
  simp only [aarch64_image]
  decide

/-- `1f 20 03 d5` at `0x1028` is `0xd503201f`, `NOP`. -/
theorem fetch_load_1028 : fetch loadMemory 0x1028#64 = some 0xd503201f#32 := by
  simp only [aarch64_image]
  decide

/-- `1f 24 03 d5` at `0x102c` is `0xd503241f`, the hint word of BTI. -/
theorem fetch_load_102c : fetch loadMemory 0x102c#64 = some 0xd503241f#32 := by
  simp only [aarch64_image]
  decide

/-- `21 1c 40 38` at `0x1030` is `0x38401c21`, `LDRB W1, [X1, #1]!`. -/
theorem fetch_load_1030 : fetch loadMemory 0x1030#64 = some 0x38401c21#32 := by
  simp only [aarch64_image]
  decide

/-! ## LDRB

A step that loads is rewritten with `MState.step_of_fetch_decode` and then with the
equation for the load that succeeds (`Instr.exec_ldrb_offset_of_load` and the two others),
whose hypothesis about the byte is a fact about `loadMemory`; what is left holds by `rfl`.
A step whose load fails is the equation for the failed load. Each expected state is the
start state with 64-bit writes of literals. -/

/-- `LDRB W1, [X0]` with X0 = `0x2001`: the byte there is `ff`. X1, which held
`0xA5A5A5A5_A5A5A501`, becomes `0x00000000_000000FF`: the byte is zero-extended, not
sign-extended, and nothing of the old value is left. Nothing else changes but the PC,
which moves from `0x1000` to `0x1004`. -/
theorem step_ldrb_offset :
    (⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0xFF#64).setPC 0x1004#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0xFF#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W2, [X1, #1]!` with X1 = `0x2000`: pre-index. The address is `0x2000 + 1`, where
the byte is `ff`, so X2 = `0xFF`; then X1 gets that address, `0x2001`. The PC moves from
`0x1004` to `0x1008`. -/
theorem step_ldrb_pre :
    (⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64, loadMemory⟩ : MState).step =
      .retired ⟨((((loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0xFF#64).writeX .w64 1 0x2001#64).setPC 0x1008#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1004 decode_38401c22 (by decide) nofun,
    Instr.exec_ldrb_pre_of_load (byte := 0xFF#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W2, [X1], #1` with X1 = `0x2000`: post-index. The address is `0x2000` itself,
where the byte is `68`, so X2 = `0x68`; then X1 gets `0x2000 + 1 = 0x2001`. The same
registers and the same offset as in `step_ldrb_pre` give another byte. The PC moves from
`0x1008` to `0x100c`. -/
theorem step_ldrb_post :
    (⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64, loadMemory⟩ : MState).step =
      .retired ⟨((((loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x2000#64).writeX .w64 2
        0x68#64).writeX .w64 1 0x2001#64).setPC 0x100c#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1008 decode_38401422 (by decide) nofun,
    Instr.exec_ldrb_post_of_load (byte := 0x68#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W0, [SP]` with SP = `0x8000`, a multiple of 16: register 31 as the base is the
stack pointer, and the byte at `0x8000` is `3c`, so X0 = `0x3C`. Read as the zero register
the base would be address 0, where nothing is mapped. The PC moves from `0x100c` to
`0x1010`. -/
theorem step_ldrb_sp :
    (⟨loadCore 0x8000#64 0x100c#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x8000#64 0x100c#64).writeX .w64 0 0x3C#64).setPC 0x1010#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_100c decode_394003e0 (by decide) (by decide),
    Instr.exec_ldrb_offset_of_load (byte := 0x3C#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- The same word with SP = `0x7ff8`, whose bits 3:0 are `1000`: the stack pointer is
misaligned, and the outcome is `unsupported` with the word. The byte at `0x7ff8` is
readable (`c3`), so the cause is the alignment alone. -/
theorem step_ldrb_sp_misaligned :
    (⟨loadCore 0x7ff8#64 0x100c#64, loadMemory⟩ : MState).step = .unsupported 0x394003e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_load_100c decode_394003e0 rfl (by decide)

/-- `LDRB W0, [SP], #1` with SP = `0x8000`: post-index with the stack pointer as the base.
X0 = `0x3C`, the byte at `0x8000`, and the stack pointer becomes `0x8001`: the writeback
goes to SP, not to the zero register. The PC moves from `0x1010` to `0x1014`. -/
theorem step_ldrb_sp_post :
    (⟨loadCore 0x8000#64 0x1010#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x8000#64 0x1010#64).writeX .w64 0 0x3C#64).writeSP .w64
        0x8001#64).setPC 0x1014#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1010 decode_384017e0 (by decide) (by decide),
    Instr.exec_ldrb_post_of_load (byte := 0x3C#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W0, [SP]` with SP = `0x8001`, the value `step_ldrb_sp_post` leaves: the load
that wrote a misaligned address back to SP retired, and the next load from SP is
`unsupported`. The byte at `0x8001` is readable (`99`). -/
theorem step_ldrb_sp_after_post :
    (⟨loadCore 0x8001#64 0x100c#64, loadMemory⟩ : MState).step = .unsupported 0x394003e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_load_100c decode_394003e0 rfl (by decide)

/-- `LDRB W0, [SP, #2048]` with SP = `0x8000`: the stack pointer is aligned, and the
address `0x8000 + 0x800 = 0x8800` lies in no region. The outcome is `dataFault`. -/
theorem step_ldrb_sp_unmapped :
    (⟨loadCore 0x8000#64 0x1014#64, loadMemory⟩ : MState).step = .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1014 decode_396003e0 (by decide) (by decide)]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- The same word with SP = `0x7ff8`: the stack pointer is misaligned, and the address
`0x7ff8 + 0x800 = 0x87f8` lies in no region either. The outcome is `unsupported`, not
`dataFault`: the SP alignment check comes before the read (priority 42 before priority 45
in R_ZFGJP, Arm ARM D1.4.5.6, p. D1-7236). -/
theorem step_ldrb_sp_misaligned_unmapped :
    (⟨loadCore 0x7ff8#64 0x1014#64, loadMemory⟩ : MState).step = .unsupported 0x396003e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_load_1014 decode_396003e0 rfl (by decide)

/-- `LDRB W1, [X0]` with X0 = `0x2001` and SP = `0x7ff8`, misaligned: the step retires as
in `step_ldrb_offset`. The base register is not 31, so the stack pointer is not looked at;
it stays `0x7ff8`. -/
theorem step_ldrb_offset_sp_misaligned :
    (⟨(loadCore 0x7ff8#64 0x1000#64).writeX .w64 0 0x2001#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff8#64 0x1000#64).writeX .w64 0 0x2001#64).writeX .w64 1
        0xFF#64).setPC 0x1004#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0xFF#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB WZR, [X0]` with X0 = `0x2001` and SP = `0x7ff8`, misaligned: the step retires,
and only the PC changes, from `0x1018` to `0x101c`. Register 31 as the target is the zero
register, so the loaded byte is dropped; and the guard for the stack pointer is about the
base register `Rn`, not about the target `Rt`. -/
theorem step_ldrb_zr :
    (⟨(loadCore 0x7ff8#64 0x1018#64).writeX .w64 0 0x2001#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1018#64).writeX .w64 0 0x2001#64).setPC 0x101c#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1018 decode_3940001f (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0xFF#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB WZR, [X0]` with X0 = `0x3000`, in the region that may be written and not read:
`dataFault`. The read is done although its result would be dropped. -/
theorem step_ldrb_zr_not_readable :
    (⟨(loadCore 0x8000#64 0x1018#64).writeX .w64 0 0x3000#64, loadMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1018 decode_3940001f (by decide) nofun]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB WZR, [X0]` with X0 = `0x4000`, an address in no region: `dataFault`. -/
theorem step_ldrb_zr_unmapped :
    (⟨(loadCore 0x8000#64 0x1018#64).writeX .w64 0 0x4000#64, loadMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1018 decode_3940001f (by decide) nofun]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB W1, [X0]` with X0 = `0x3000`: the bytes there have values (`11`) and the region
may be written, but not read. The outcome is `dataFault`: a load needs read permission. -/
theorem step_ldrb_not_readable :
    (⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x3000#64, loadMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB W2, [X1, #1]!` with X1 = `0x200f`, the last byte of the data region: pre-index
reads at `0x200f + 1 = 0x2010`, which lies in no region. The outcome is `dataFault`. -/
theorem step_ldrb_pre_unmapped :
    (⟨(loadCore 0x8000#64 0x1004#64).writeX .w64 1 0x200f#64, loadMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_load_1004 decode_38401c22 (by decide) nofun]
  exact Instr.exec_ldrb_pre_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB W2, [X1], #1` with the same X1 = `0x200f`: post-index reads at `0x200f` itself,
where the byte is `0c`, and retires: X2 = `0x0C`, and X1 becomes `0x2010`, an address that
is not mapped; it is written back and not read. The PC moves from `0x1008` to `0x100c`. -/
theorem step_ldrb_post_last_byte :
    (⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x200f#64, loadMemory⟩ : MState).step =
      .retired ⟨((((loadCore 0x8000#64 0x1008#64).writeX .w64 1 0x200f#64).writeX .w64 2
        0x0C#64).writeX .w64 1 0x2010#64).setPC 0x100c#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1008 decode_38401422 (by decide) nofun,
    Instr.exec_ldrb_post_of_load (byte := 0x0C#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- The word `38401c21` at `0x1030`, `LDRB W1, [X1, #1]!` with X1 = `0x2000`: writeback
with the base register as the target, which is CONSTRAINED UNPREDICTABLE. `decode` gives
`none` for it, and the outcome is `unsupported` with the word. -/
theorem step_ldrb_overlap_unsupported :
    (⟨(loadCore 0x8000#64 0x1030#64).writeX .w64 1 0x2000#64, loadMemory⟩ : MState).step =
      .unsupported 0x38401c21#32 :=
  MState.step_unsupported_of_decode_none fetch_load_1030 decode_38401c21

/-! ## CBZ and CBNZ -/

/-- `CBZ W1` with `imm19 = 6` and X1 = 0: the register is zero, so the branch is taken.
The PC moves from `0x101c` to `0x101c + 24 = 0x1034`: the offset is added to the address
of the CBZ itself. Nothing else changes; the stack pointer `0x7ff8` is not looked at. -/
theorem step_cbz_taken :
    (⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x0#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x0#64).setPC 0x1034#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_101c decode_340000c1 (by decide) nofun]
  rfl

/-- The same `CBZ W1` with X1 = `0xDEADBEEF_00000000`: the 32-bit form tests bits 31:0
only, which are zero, so the branch is taken to `0x1034` although X1 is not zero. -/
theorem step_cbz_taken_upper :
    (⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0xDEADBEEF00000000#64, loadMemory⟩ :
        MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0xDEADBEEF00000000#64).setPC
        0x1034#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_101c decode_340000c1 (by decide) nofun]
  rfl

/-- The same `CBZ W1` with X1 = 1: the register is not zero, so the branch is not taken.
The PC moves from `0x101c` to `0x1020`, the next instruction. -/
theorem step_cbz_not_taken :
    (⟨(loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x1#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x101c#64).writeX .w64 1 0x1#64).setPC 0x1020#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_101c decode_340000c1 (by decide) nofun]
  rfl

/-- `CBNZ W2` with `imm19 = 0x7FFFF` and X2 = `0x61`: the register is not zero, so the
branch is taken. `0x7FFFF` is `-1` as a signed 19-bit number, the offset is `-4`, and the
PC moves from `0x1020` back to `0x101c`. -/
theorem step_cbnz_taken :
    (⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x61#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x61#64).setPC 0x101c#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1020 decode_35ffffe2 (by decide) nofun]
  rfl

/-- The same `CBNZ W2` with X2 = 0: the branch is not taken, and the PC moves from
`0x1020` to `0x1024`. -/
theorem step_cbnz_not_taken :
    (⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x0#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x0#64).setPC 0x1024#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1020 decode_35ffffe2 (by decide) nofun]
  rfl

/-- The same `CBNZ W2` with X2 = `0x00000001_00000000`: bits 31:0 are zero, so for the
32-bit form the register is zero and the branch is not taken, although X2 is not zero. -/
theorem step_cbnz_not_taken_upper :
    (⟨(loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x100000000#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff8#64 0x1020#64).writeX .w64 2 0x100000000#64).setPC
        0x1024#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1020 decode_35ffffe2 (by decide) nofun]
  rfl

/-! ## MOVZ and NOP -/

/-- `MOVZ W1, #0x8001, LSL #16` with X1 = `0xDEADBEEF_DEADBEEF`: the immediate is placed at
bits 31:16, `0x8001 * 2^16 = 0x80010000`, and every other bit of X1 is zero:
`0x00000000_80010000`. Bit 31 is set and bits 63:32 are still zero: the 32-bit write does
not extend the sign. The PC moves from `0x1024` to `0x1028`. -/
theorem step_movz :
    (⟨(loadCore 0x7ff8#64 0x1024#64).writeX .w64 1 0xDEADBEEFDEADBEEF#64, loadMemory⟩ :
        MState).step =
      .retired ⟨(((loadCore 0x7ff8#64 0x1024#64).writeX .w64 1 0xDEADBEEFDEADBEEF#64).writeX
        .w64 1 0x0000000080010000#64).setPC 0x1028#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1024 decode_52b00021 (by decide) nofun]
  rfl

/-- `NOP`: only the PC changes, from `0x1028` to `0x102c`. -/
theorem step_nop :
    (⟨loadCore 0x7ff8#64 0x1028#64, loadMemory⟩ : MState).step =
      .retired ⟨(loadCore 0x7ff8#64 0x1028#64).setPC 0x102c#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1028 decode_d503201f (by decide) nofun]
  rfl

/-- The word `d503241f` at `0x102c`, the hint word of BTI: the model decodes the one hint
word NOP only, so the outcome is `unsupported` with the word. That is "no claim", not a
claim that the word is UNDEFINED. -/
theorem step_hint_unsupported :
    (⟨loadCore 0x8000#64 0x102c#64, loadMemory⟩ : MState).step = .unsupported 0xd503241f#32 :=
  MState.step_unsupported_of_decode_none fetch_load_102c decode_d503241f

/-! ## More loads on the second memory -/

/-- `LDRB W1, [X0]` with X0 = `0x1800`, in the region that may be read and not written:
the byte there is `5a`, and X1 = `0x5A`. A load needs read permission only. -/
theorem step_ldrb_read_only :
    (⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1800#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1800#64).writeX .w64 1
        0x5A#64).setPC 0x1004#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0x5A#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W1, [X0]` with X0 = `0x1000`, the address of the instruction itself: the code
region is readable as well as executable, so the load succeeds. The byte at `0x1000` is
`01`, the least significant byte of the word `39400001`, and X1 = `0x01`. -/
theorem step_ldrb_from_code :
    (⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1000#64, loadMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x8000#64 0x1000#64).writeX .w64 0 0x1000#64).writeX .w64 1
        0x01#64).setPC 0x1004#64, loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_1000 decode_39400001 (by decide) nofun,
    Instr.exec_ldrb_offset_of_load (byte := 0x01#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W0, [SP]` with SP = `0x7ff0`, another multiple of 16: the byte at `0x7ff0` is
`f0`, and X0 = `0xF0`. The guard looks at the stack pointer, not at a fixed address. -/
theorem step_ldrb_sp_low :
    (⟨loadCore 0x7ff0#64 0x100c#64, loadMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0xF0#64).setPC 0x1010#64,
        loadMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_load_100c decode_394003e0 (by decide) (by decide),
    Instr.exec_ldrb_offset_of_load (byte := 0xF0#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- `LDRB W0, [SP], #1` with SP = `0x8001`: the post-index form with a misaligned stack
pointer is `unsupported` too. The byte at `0x8001` is readable (`99`). -/
theorem step_ldrb_sp_post_misaligned :
    (⟨loadCore 0x8001#64 0x1010#64, loadMemory⟩ : MState).step = .unsupported 0x384017e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_load_1010 decode_384017e0 rfl (by decide)

/-! ## The third memory: every form with the stack pointer as the base -/

/-- Every mapped byte of `stackMemory` has a value, and its regions do not overlap. -/
theorem stackMemory_wellFormed : stackMemory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- `e0 0f 41 38` at `0x1000` of `stackMemory` is `0x38410fe0`, `LDRB W0, [SP, #16]!`. -/
theorem fetch_stack_1000 : fetch stackMemory 0x1000#64 = some 0x38410fe0#32 := by
  simp only [aarch64_image]
  decide

/-- `e0 17 40 39` at `0x1004` is `0x394017e0`, `LDRB W0, [SP, #5]`. -/
theorem fetch_stack_1004 : fetch stackMemory 0x1004#64 = some 0x394017e0#32 := by
  simp only [aarch64_image]
  decide

/-- `01 00 40 39` at `0x1008` is `0x39400001`, `LDRB W1, [X0]`. -/
theorem fetch_stack_1008 : fetch stackMemory 0x1008#64 = some 0x39400001#32 := by
  simp only [aarch64_image]
  decide

/-- The four bytes at `0x3000`, which may be executed and not read, are fetched: the word
`0xd65f03c0`. So the bytes are there, and a load from them fails for the permission
alone. -/
theorem fetch_stack_3000 : fetch stackMemory 0x3000#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- `LDRB W0, [SP, #16]!` with SP = `0x7ff0`: pre-index with the stack pointer as the
base. The stack pointer is a multiple of 16; the address is `0x7ff0 + 16 = 0x8000`, where
the byte is `3c`. X0 = `0x3C`, the stack pointer becomes `0x8000`, and the PC moves from
`0x1000` to `0x1004`. -/
theorem step_ldrb_sp_pre :
    (⟨loadCore 0x7ff0#64 0x1000#64, stackMemory⟩ : MState).step =
      .retired ⟨(((loadCore 0x7ff0#64 0x1000#64).writeX .w64 0 0x3C#64).writeSP .w64
        0x8000#64).setPC 0x1004#64, stackMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_stack_1000 decode_38410fe0 (by decide) (by decide),
    Instr.exec_ldrb_pre_of_load (byte := 0x3C#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- The same word with SP = `0x7ff8`: the stack pointer is misaligned, and the outcome is
`unsupported` with the word, although the byte at `0x7ff8 + 16 = 0x8008` is readable
(`08`). The pre-index form is guarded as the others are. -/
theorem step_ldrb_sp_pre_misaligned :
    (⟨loadCore 0x7ff8#64 0x1000#64, stackMemory⟩ : MState).step =
      .unsupported 0x38410fe0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_stack_1000 decode_38410fe0 rfl (by decide)

/-- `LDRB W0, [SP, #5]` with SP = `0x8000`: the stack pointer is a multiple of 16 and the
address `0x8005` is odd. The load is done: X0 = `0x05`, and the PC moves from `0x1004` to
`0x1008`. The guard is about the stack pointer, not about the address. -/
theorem step_ldrb_sp_odd_offset :
    (⟨loadCore 0x8000#64 0x1004#64, stackMemory⟩ : MState).step =
      .retired ⟨((loadCore 0x8000#64 0x1004#64).writeX .w64 0 0x05#64).setPC 0x1008#64,
        stackMemory⟩ := by
  rw [MState.step_of_fetch_decode fetch_stack_1004 decode_394017e0 (by decide) (by decide),
    Instr.exec_ldrb_offset_of_load (byte := 0x05#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-- The same word with SP = `0x7ffb`: the address `0x7ffb + 5 = 0x8000` is a multiple of
16 and the stack pointer is not. The outcome is `unsupported` with the word: "regardless of
any offset applied by the instruction" (R_RDMXG, Arm ARM D1.4.10.2, p. D1-7259). -/
theorem step_ldrb_sp_odd_misaligned :
    (⟨loadCore 0x7ffb#64 0x1004#64, stackMemory⟩ : MState).step =
      .unsupported 0x394017e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_stack_1004 decode_394017e0 rfl (by decide)

/-- `LDRB W1, [X0]` with X0 = `0x3000`, in the region that may be executed and not read:
`dataFault`. Execute permission does not allow a load; `fetch_stack_3000` fetches the same
bytes. -/
theorem step_ldrb_execute_only :
    (⟨(loadCore 0x8000#64 0x1008#64).writeX .w64 0 0x3000#64, stackMemory⟩ : MState).step =
      .dataFault := by
  rw [MState.step_of_fetch_decode fetch_stack_1008 decode_39400001 (by decide) nofun]
  exact Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-! ## Branch targets far away, and addresses that wrap -/

/-- `CBZ WZR` with `imm19 = 0x100`, the word `3400201f`, at `0x1000`: the offset is
`4 * 0x100 = 0x400`, and the PC becomes `0x1400`. -/
theorem exec_cbz_far :
    (Instr.compareBranch .w32 .cbz 31 0x100#19).exec ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x1400#64, loadMemory⟩ := rfl

/-- `CBZ XZR` with `imm19 = 0x40000`, the word `b480001f`, at `0x200000`: `0x40000` is the
sign bit alone, `-2^18`, so the offset is `-2^20 = -0x100000`, the largest backward branch,
and the PC becomes `0x100000`. -/
theorem exec_cbz_largest_backward :
    (Instr.compareBranch .w64 .cbz 31 0x40000#19).exec
        ⟨loadCore 0x8000#64 0x200000#64, loadMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0x200000#64).setPC 0x100000#64, loadMemory⟩ := rfl

/-- `CBNZ X30` with `imm19 = 0x3FFFF`, the word `b57ffffe`, at `0x1000`: X30 holds
`0xA5A5A5A5_A5A5A51E`, which is not zero. The offset is `4 * (2^18 - 1) = 0xffffc`, the
largest forward branch, and the PC becomes `0x1000 + 0xffffc = 0x100ffc`. -/
theorem exec_cbnz_largest_forward :
    (Instr.compareBranch .w64 .cbnz 30 0x3ffff#19).exec
        ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0x1000#64).setPC 0x100ffc#64, loadMemory⟩ := rfl

/-- `CBZ XZR` with `imm19 = 0x7FFFF`, the word `b4ffffff`, at PC 0: the offset is `-4`, and
the target `0 - 4` wraps below zero to `0xFFFFFFFF_FFFFFFFC`. The sum is on 64 bits. -/
theorem exec_cbz_wraps :
    (Instr.compareBranch .w64 .cbz 31 0x7ffff#19).exec ⟨loadCore 0x8000#64 0x0#64, loadMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0x0#64).setPC 0xFFFFFFFFFFFFFFFC#64, loadMemory⟩ := rfl

/-- `MOVZ X1, #0x8001, LSL #16`, the word `d2b00021`: the 64-bit form with `hw = 1`. X1 =
`0x8001 * 2^16`, which is `0x00000000_80010000`; the PC moves from `0x1000` to `0x1004`. -/
theorem exec_movz_x_shifted :
    (Instr.moveWide .w64 .movz 1 0x8001#16 1#2).exec ⟨loadCore 0x8000#64 0x1000#64, loadMemory⟩ =
      .retired ⟨((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0000000080010000#64).setPC
        0x1004#64, loadMemory⟩ := rfl

/-- `LDRB W2, [X1, #-1]!`, the word `385ffc22`, with X1 = 0, in the first example memory:
the address `0 - 1` wraps to `0xFFFFFFFF_FFFFFFFF`, the last byte of the address space,
which is mapped and readable there and holds `d6`. X2 = `0xD6`, and X1 becomes
`0xFFFFFFFF_FFFFFFFF`. The address is added on 64 bits. -/
theorem exec_ldrb_pre_wraps :
    (Instr.loadStoreImm .ldrb 2 1 (.preIndex 0x1ff#9)).exec
        ⟨(loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0#64, memory⟩ =
      .retired ⟨((((loadCore 0x8000#64 0x1000#64).writeX .w64 1 0x0#64).writeX .w64 2
        0xD6#64).writeX .w64 1 0xFFFFFFFFFFFFFFFF#64).setPC 0x1004#64, memory⟩ := by
  rw [Instr.exec_ldrb_pre_of_load (byte := 0xD6#8) _ (by simp only [aarch64_image]; decide)]
  rfl

/-! ## CBZ and LDRB at the last instruction address -/

/-- The word at the last instruction address of `lastLdrbMemory` is `0x39400001`. -/
theorem fetch_lastLdrb :
    fetch lastLdrbMemory 0xFFFFFFFFFFFFFFFC#64 = some 0x39400001#32 := by
  simp only [aarch64_image]
  decide

/-- The word at the last instruction address of `lastLdrbSpMemory` is `0x394003e0`. -/
theorem fetch_lastLdrbSp :
    fetch lastLdrbSpMemory 0xFFFFFFFFFFFFFFFC#64 = some 0x394003e0#32 := by
  simp only [aarch64_image]
  decide

/-- The word at the last instruction address of `lastCbzMemory` is `0xb4ffffff`. -/
theorem fetch_lastCbz :
    fetch lastCbzMemory 0xFFFFFFFFFFFFFFFC#64 = some 0xb4ffffff#32 := by
  simp only [aarch64_image]
  decide

/-- `LDRB W1, [X0]` at the last instruction address, with X0 = `0x2000`, where nothing is
mapped in `lastLdrbMemory`: the outcome is `unsupported` with the word, not `dataFault`.
The guard at the last instruction address comes before the instruction is executed. -/
theorem step_ldrb_last_address :
    (⟨(loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64).writeX .w64 0 0x2000#64, lastLdrbMemory⟩ :
        MState).step = .unsupported 0x39400001#32 :=
  MState.step_unsupported_of_last_address fetch_lastLdrb rfl

/-- The load of that step, executed by itself, fails: `Instr.exec` gives `dataFault`. So
`step_ldrb_last_address` is about a load that would fault. -/
theorem exec_ldrb_last_address_faults :
    (Instr.loadStoreImm .ldrb 1 0 (.unsignedOffset 0#12)).exec
        ⟨(loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64).writeX .w64 0 0x2000#64, lastLdrbMemory⟩ =
      .dataFault :=
  Instr.exec_ldrb_offset_of_fault _ (by simp only [aarch64_image]; decide)

/-- `LDRB W0, [SP]` at the last instruction address with SP = `0x7ff8`, misaligned: the
outcome is `unsupported` with the word. Both guards apply here, the one for the last
instruction address and the one for the stack pointer; this is the first. -/
theorem step_ldrb_sp_last_address :
    (⟨loadCore 0x7ff8#64 0xFFFFFFFFFFFFFFFC#64, lastLdrbSpMemory⟩ : MState).step =
      .unsupported 0x394003e0#32 :=
  MState.step_unsupported_of_last_address fetch_lastLdrbSp rfl

/-- The same step from the other guard: `MState.step_unsupported_of_sp_misaligned` has no
premise about the PC, and gives the same outcome. -/
theorem step_ldrb_sp_last_address_misaligned :
    (⟨loadCore 0x7ff8#64 0xFFFFFFFFFFFFFFFC#64, lastLdrbSpMemory⟩ : MState).step =
      .unsupported 0x394003e0#32 :=
  MState.step_unsupported_of_sp_misaligned fetch_lastLdrbSp decode_394003e0 rfl (by decide)

/-- `CBZ XZR` at the last instruction address: the outcome is `unsupported` with the word,
although the branch would be taken and would set the PC itself. -/
theorem step_cbz_last_address :
    (⟨loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64, lastCbzMemory⟩ : MState).step =
      .unsupported 0xb4ffffff#32 :=
  MState.step_unsupported_of_last_address fetch_lastCbz rfl

/-- The CBZ of that step, executed by itself, is taken: the zero register is zero, and the
PC becomes `0xFFFFFFFF_FFFFFFFC - 4 = 0xFFFFFFFF_FFFFFFF8`. `MState.step` does not call
`Instr.exec` at that address, so this outcome is not the outcome of a step. -/
theorem exec_cbz_last_address_taken :
    (Instr.compareBranch .w64 .cbz 31 0x7ffff#19).exec
        ⟨loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64, lastCbzMemory⟩ =
      .retired ⟨(loadCore 0x8000#64 0xFFFFFFFFFFFFFFFC#64).setPC 0xFFFFFFFFFFFFFFF8#64,
        lastCbzMemory⟩ := rfl

end Silmaril.Machine.AArch64.Step.Examples
