module

public import Silmaril.Machine.AArch64.Step.Examples.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms

/-!
# AArch64 step: worked examples

Steps of the example machine of `Silmaril.Machine.AArch64.Step.Examples.Defs`, with the
expected states worked out by hand. They are evidence for `fetch`, `Instr.exec` and
`MState.step`.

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

The example memory holds no B.cond and no ORR, so the examples for these two are about
`Instr.exec` on the example states, not about a whole step. Whole steps over these words
are in `Silmaril.Machine.AArch64.Rel.Examples.Thms`, on a memory that holds them.

Every fact is checked by the kernel. A fact about the memory is proved by the recipe of
`Silmaril.Machine.AArch64.Memory.Image.Thms`, `simp only [aarch64_image]` then `decide`. A
step that faults or is `unsupported` is proved by the general statement for its cause,
applied to such a fact. A step that retires is rewritten with
`MState.step_of_fetch_decode` and then holds by `rfl`. An `Outcome` holds a register file,
which is a function, so equality of outcomes is not decided by `decide`.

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
  rw [MState.step_of_fetch_decode fetch_1000 decode_2b010000 (by decide)]
  rfl

/-- `CSINV W0, W0, WZR, CC` with C = 1: the condition CC (C = 0) does not hold, so W0
becomes NOT WZR = `0xFFFFFFFF`. The flags stay, and the PC moves to `0x1008`. -/
theorem step_csinv : (⟨core1, memory⟩ : MState).step = .retired ⟨core2, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1004 decode_5a9f3000 (by decide)]
  rfl

/-- `RET`: the PC becomes X30 = `0x4000`. Nothing else changes. -/
theorem step_ret :
    (⟨core2, memory⟩ : MState).step = .retired ⟨core2.setPC 0x4000#64, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_1008 decode_d65f03c0 (by decide)]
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
  rw [MState.step_of_fetch_decode fetch_5000 decode_6b01001f (by decide)]
  rfl

/-- `CSEL W0, W0, W2, LE` after that compare: LE holds, so W0 is written with W0. -/
theorem step_csel : (⟨second1, memory⟩ : MState).step = .retired ⟨second2, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_5004 decode_1a82d000 (by decide)]
  rfl

/-- `SUB X0, X1, X0`, a 64-bit subtraction that wraps: `1 - 0xFFFFFFFF`. The flags stay. -/
theorem step_sub : (⟨second2, memory⟩ : MState).step = .retired ⟨second3, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_5008 decode_cb000020 (by decide)]
  rfl

/-- `ADD X0, X1, X2, LSL #3`: X2 = 5 is shifted left by 3 before the addition. -/
theorem step_add_shifted :
    (⟨second3, memory⟩ : MState).step = .retired ⟨second4, memory⟩ := by
  rw [MState.step_of_fetch_decode fetch_500C decode_8b020c20 (by decide)]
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
  rw [MState.step_of_fetch_decode fetch_3000 decode_d65f03c0 (by decide)]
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
  rw [MState.step_of_fetch_decode fetch_1008 decode_d65f03c0 (by decide)]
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

end Silmaril.Machine.AArch64.Step.Examples
