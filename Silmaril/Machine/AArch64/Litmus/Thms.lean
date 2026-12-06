module

public import Silmaril.Machine.AArch64.Litmus.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms
public import Silmaril.Machine.AArch64.State.Thms

/-!
# AArch64 litmus tests: `w-zero-ext`, `subs-carry-polarity`, `subs-carry-polarity-borrow`

Statements about `Silmaril.Machine.AArch64.Litmus.Defs`. That module says what a litmus
test is here, how its words are pinned, and why the numbers of each test were chosen.

## `w-zero-ext`: a 32-bit write clears bits 63:32

The rule: "When the data size is 32 bits, the lower 32 bits of the register are used and
the upper 32 bits are ignored on a read and cleared to zero on a write." (Arm ARM
DDI 0487 M.d, C1.2.6.1, p. C1-351.)

### The statements

* **The test is what it says.** `wZeroExt_decodes`: the word decodes to
  `ADD W0, W1, W2` with `LSL #0`. `wZeroExt_entry`: the initial PC is the address of the
  word. `wZeroExt_memory_wellFormed`: the memory of the test is
  well-formed, so the fetch cannot fail for a missing byte. `wZeroExt_fetch`: the word is
  fetched at `0x1000`.
* **The test passes.** `wZeroExt_passes`: one step from the initial state retires in
  `wZeroExtAfter`, with the memory unchanged.
* **The expected state, read back as plain values.** `wZeroExt_x0`: all 64 bits of X0 are
  `0x00000000_80000000`. `wZeroExt_x1`, `wZeroExt_x2`: X1 and X2 keep all 64 bits, the junk
  in their upper halves included. `wZeroExt_nzcv`: the flags are those before the step.
  `wZeroExt_pc`: the PC is `0x1004`.
* **The step is not one of the two wrong writes.** `wZeroExt_not_kept`: the outcome is not
  the state in which bits 63:32 of X0 are kept. `wZeroExt_not_signExtended`: it is not the
  state in which the 32-bit result is sign-extended.

`wZeroExtAfter` is written with a 64-bit write of a 64-bit literal, and the five read-backs
are checked by `decide` on that definition. So `wZeroExt_passes` compares what the model
computes through its 32-bit write with a value that does not go through that write.

### What is not claimed

One step of this model on one initial state. The two negative statements exclude two
particular wrong states and no others; that the outcome is exactly `wZeroExtAfter` is
`wZeroExt_passes`. Nothing here compares the model with hardware or with another model.

## `subs-carry-polarity` and `subs-carry-polarity-borrow`: C = 1 means no borrow

The rule: after SUBS (and CMP, its alias), the carry flag is 1 when the subtraction did not
borrow and 0 when it did. x86 sets its carry flag the other way round
(`Silmaril.Machine.AArch64.Litmus.Defs` names the source of this sentence). The A64 part of
the Arm ARM has no prose sentence for this. It follows from the Operation of SUBS (shifted
register) (Arm ARM C6.2.465; `subs_addsub_shift.xml:231-240`), which computes
`AddWithCarry{datasize}(operand1, NOT operand2, '1')`, and from `AddWithCarry`
(`shared_pseudocode.xml:41060-41070`). `addWithCarry_not_true_c` of
`Silmaril.Machine.AArch64.Flags.Thms` is the statement for all operands: C is set exactly
when the second operand is at most the first, as unsigned numbers.

The two tests are the same word, `subs w0, w1, w2`, on two initial states: `5 - 3`, which
does not borrow, and `3 - 5`, which does.

### The statements

For `subs-carry-polarity` (`subsCarryPolarity`), and with the same names after
`subsCarryPolarityBorrow_` for `subs-carry-polarity-borrow`:

* **The test is what it says.** `subsCarryPolarity_decodes`: the word decodes to
  `SUBS W0, W1, W2` with `LSL #0`. `subsCarryPolarity_entry`: the initial PC is the address
  of the word. `subsCarryPolarity_memory_wellFormed`: the memory of the test is
  well-formed. `subsCarryPolarity_fetch`: the word is fetched at `0x1000`.
* **The test passes.** `subsCarryPolarity_passes`: one step from the initial state retires
  in `subsCarryPolarityAfter`, with the memory unchanged.
* **The expected state, read back as plain values.** `subsCarryPolarity_x0`: all 64 bits of
  X0 are `0x00000000_00000002` (`0x00000000_FFFFFFFE` in the second test).
  `subsCarryPolarity_x1`, `subsCarryPolarity_x2`: X1 and X2 keep all 64 bits.
  `subsCarryPolarity_nzcv`: the flags are N=0 Z=0 C=1 V=0 (N=1 Z=0 C=0 V=0 in the second
  test). `subsCarryPolarity_pc`: the PC is `0x1004`.
* **The carry is not the borrow.** `subsCarryPolarity_not_x86`: the outcome is not the
  expected state with C replaced by the borrow, "W1 is below W2 as unsigned numbers", which
  is what the x86 polarity would give. In the first test the borrow is false and C is 1; in
  the second the borrow is true and C is 0. These two statements follow from the `_passes`
  theorems and add no evidence to them: they show what the wrong reading would give.

The expected states are written with a 64-bit write of a 64-bit literal and with four flag
literals, and the read-backs are checked by `decide` on those definitions. So the two
`_passes` theorems compare what the model computes through its 32-bit write and its
`addWithCarry` with values that go through neither. The values were worked out by hand
from `AddWithCarry`; the arithmetic is at `subsCarryPolarityAfter` and
`subsCarryPolarityBorrowAfter`.

### What is not claimed

One step of this model on each of two initial states. The two tests show the polarity on
`5 - 3` and `3 - 5` only; the statement for all operands is `addWithCarry_not_true_c`. Each
negative statement excludes one wrong state. Nothing here compares the model with hardware
or with another model, and nothing is stated about x86 beyond the sentence above.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-! ## `w-zero-ext`: the test is what it says -/

/-- The word `0x0b020020` decodes to ADD (shifted register), 32-bit, no flag write,
`Rd = 0`, `Rn = 1`, `Rm = 2`, `LSL #0`: `add w0, w1, w2` (Arm ARM C6.2.6). -/
theorem wZeroExt_decodes :
    wZeroExt.words.map decode = [some (.addSubShifted .w32 .add false 0 1 2 .lsl 0)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem wZeroExt_entry : wZeroExt.core.pc = wZeroExt.base := by decide

/-- The memory of the test is well-formed for the mapping granularity 4: one region of four
bytes at `0x1000`, and each of them has a value. -/
theorem wZeroExt_memory_wellFormed : wZeroExt.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `20 00 02 0b` at `0x1000` are the word `0x0b020020`. -/
theorem wZeroExt_fetch : fetch wZeroExt.memory 0x1000#64 = some 0x0b020020#32 := by
  simp only [aarch64_image]
  decide

/-! ## `w-zero-ext`: the test passes -/

/-- **`w-zero-ext` passes.** One step from the initial state retires in `wZeroExtAfter`:
W1 + W2 = `0x7FFFFFFF + 1 = 0x80000000` is written to W0, which clears bits 63:32 of X0;
the flags, X1, X2 and the memory are unchanged; the PC is `0x1004`. -/
theorem wZeroExt_passes : wZeroExt.Passes := by
  change wZeroExt.initial.step = .retired ⟨wZeroExtAfter, wZeroExt.memory⟩
  rw [MState.step_of_fetch_decode wZeroExt_fetch (instr := .addSubShifted .w32 .add false
    0#5 1#5 2#5 .lsl 0#6) (by decide) (by decide) nofun]
  rfl

/-! ## `w-zero-ext`: the expected state, read back -/

/-- All 64 bits of X0 after the step: bit 31 is set and bits 63:32 are zero. -/
theorem wZeroExt_x0 : wZeroExtAfter.readX .w64 0#5 = 0x0000000080000000#64 := by decide

/-- X1 keeps all 64 bits: the instruction reads W1 and writes nothing to X1. -/
theorem wZeroExt_x1 : wZeroExtAfter.readX .w64 1#5 = 0xAAAAAAAA7FFFFFFF#64 := by decide

/-- X2 keeps all 64 bits: the instruction reads W2 and writes nothing to X2. -/
theorem wZeroExt_x2 : wZeroExtAfter.readX .w64 2#5 = 0xBBBBBBBB00000001#64 := by decide

/-- The flags are those before the step, N=1 Z=0 C=1 V=0: ADD does not write them
(`add_addsub_shift.xml:213-219`). -/
theorem wZeroExt_nzcv : wZeroExtAfter.nzcv = ⟨true, false, true, false⟩ := by decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem wZeroExt_pc : wZeroExtAfter.pc = 0x1004#64 := by decide

/-! ## `w-zero-ext`: the step is not one of the two wrong writes -/

/-- Not the result of a write that keeps bits 63:32 (`0x12345678_80000000`). -/
theorem wZeroExt_not_kept :
    wZeroExt.initial.step ≠ .retired
      ⟨(wZeroExtBefore.writeX .w64 0#5 0x1234567880000000#64).setPC 0x1004#64,
        wZeroExt.memory⟩ := by
  rw [show wZeroExt.initial.step = _ from wZeroExt_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.readX .w64 0#5)
    (Outcome.retired.inj same)) (by decide)

/-- Not the result of a write that sign-extends (`0xFFFFFFFF_80000000`). -/
theorem wZeroExt_not_signExtended :
    wZeroExt.initial.step ≠ .retired
      ⟨(wZeroExtBefore.writeX .w64 0#5 0xFFFFFFFF80000000#64).setPC 0x1004#64,
        wZeroExt.memory⟩ := by
  rw [show wZeroExt.initial.step = _ from wZeroExt_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.readX .w64 0#5)
    (Outcome.retired.inj same)) (by decide)

/-! ## `subs-carry-polarity` -/

/-- The word `0x6b020020` decodes to SUBS (shifted register), 32-bit, with flag write,
`Rd = 0`, `Rn = 1`, `Rm = 2`, `LSL #0`: `subs w0, w1, w2` (Arm ARM C6.2.465). -/
theorem subsCarryPolarity_decodes :
    subsCarryPolarity.words.map decode =
      [some (.addSubShifted .w32 .sub true 0 1 2 .lsl 0)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem subsCarryPolarity_entry : subsCarryPolarity.core.pc = subsCarryPolarity.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4: one region of four
bytes at `0x1000`, and each of them has a value. -/
theorem subsCarryPolarity_memory_wellFormed : subsCarryPolarity.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `20 00 02 6b` at `0x1000` are the word `0x6b020020`. -/
theorem subsCarryPolarity_fetch :
    fetch subsCarryPolarity.memory 0x1000#64 = some 0x6b020020#32 := by
  simp only [aarch64_image]
  decide

/-- **`subs-carry-polarity` passes.** One step from the initial state retires in
`subsCarryPolarityAfter`: W1 - W2 = `5 - 3 = 2` is written to W0, which clears bits 63:32
of X0; the flags are N=0 Z=0 C=1 V=0; X1, X2 and the memory are unchanged; the PC is
`0x1004`. The subtraction does not borrow, and C is 1. -/
theorem subsCarryPolarity_passes : subsCarryPolarity.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode subsCarryPolarity_fetch (instr :=
    .addSubShifted .w32 .sub true 0#5 1#5 2#5 .lsl 0#6) (by decide) (by decide) nofun]
  rfl

/-- All 64 bits of X0 after the step: the 32-bit result `2`, and bits 63:32 zero. -/
theorem subsCarryPolarity_x0 :
    subsCarryPolarityAfter.readX .w64 0#5 = 0x0000000000000002#64 := by
  decide

/-- X1 keeps all 64 bits: the instruction reads W1 and writes nothing to X1. -/
theorem subsCarryPolarity_x1 :
    subsCarryPolarityAfter.readX .w64 1#5 = 0xAAAAAAAA00000005#64 := by
  decide

/-- X2 keeps all 64 bits: the instruction reads W2 and writes nothing to X2. -/
theorem subsCarryPolarity_x2 :
    subsCarryPolarityAfter.readX .w64 2#5 = 0xBBBBBBBB00000003#64 := by
  decide

/-- The flags after the step are N=0 Z=0 C=1 V=0: all four differ from the flags before. -/
theorem subsCarryPolarity_nzcv :
    subsCarryPolarityAfter.nzcv = ⟨false, false, true, false⟩ := by
  decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem subsCarryPolarity_pc : subsCarryPolarityAfter.pc = 0x1004#64 := by decide

/-- **The carry is not the borrow.** The outcome is not `subsCarryPolarityAfter` with C
replaced by the borrow, "W1 is below W2 as unsigned numbers". Here `5 < 3` is false, so
that state has C = 0, and the step gives C = 1. With the x86 polarity, where the carry flag
after a subtraction is the borrow, the step would give that state and this statement would
be false.

This statement follows from `subsCarryPolarity_passes`: the proof rewrites the step with it
and then compares two flag values. So it would hold with any other wrong flag in that
place, and it adds no evidence to `subsCarryPolarity_passes`. It is here to show a reader
what the wrong reading would give. -/
theorem subsCarryPolarity_not_x86 :
    subsCarryPolarity.initial.step ≠ .retired
      ⟨subsCarryPolarityAfter.setNZCV ⟨false, false,
          decide ((subsCarryPolarityBefore.readX .w32 1#5).toNat <
            (subsCarryPolarityBefore.readX .w32 2#5).toNat), false⟩,
        subsCarryPolarity.memory⟩ := by
  rw [show subsCarryPolarity.initial.step = _ from subsCarryPolarity_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.nzcv.c)
    (Outcome.retired.inj same)) (by decide)

/-! ## `subs-carry-polarity-borrow` -/

/-- The word `0x6b020020` decodes to SUBS (shifted register), 32-bit, with flag write,
`Rd = 0`, `Rn = 1`, `Rm = 2`, `LSL #0`: `subs w0, w1, w2` (Arm ARM C6.2.465). -/
theorem subsCarryPolarityBorrow_decodes :
    subsCarryPolarityBorrow.words.map decode =
      [some (.addSubShifted .w32 .sub true 0 1 2 .lsl 0)] := by
  decide

/-- The test starts at its word: the initial PC is the address of the word. -/
theorem subsCarryPolarityBorrow_entry :
    subsCarryPolarityBorrow.core.pc = subsCarryPolarityBorrow.base := by
  decide

/-- The memory of the test is well-formed for the mapping granularity 4: one region of four
bytes at `0x1000`, and each of them has a value. -/
theorem subsCarryPolarityBorrow_memory_wellFormed :
    subsCarryPolarityBorrow.memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `20 00 02 6b` at `0x1000` are the word `0x6b020020`. -/
theorem subsCarryPolarityBorrow_fetch :
    fetch subsCarryPolarityBorrow.memory 0x1000#64 = some 0x6b020020#32 := by
  simp only [aarch64_image]
  decide

/-- **`subs-carry-polarity-borrow` passes.** One step from the initial state retires in
`subsCarryPolarityBorrowAfter`: W1 - W2 = `3 - 5 = 0xFFFFFFFE` is written to W0, which
clears bits 63:32 of X0; the flags are N=1 Z=0 C=0 V=0; X1, X2 and the memory are
unchanged; the PC is `0x1004`. The subtraction borrows, and C is 0. -/
theorem subsCarryPolarityBorrow_passes : subsCarryPolarityBorrow.Passes := by
  rw [Litmus.Passes, MState.step_of_fetch_decode subsCarryPolarityBorrow_fetch (instr :=
    .addSubShifted .w32 .sub true 0#5 1#5 2#5 .lsl 0#6) (by decide) (by decide) nofun]
  rfl

/-- All 64 bits of X0 after the step: the 32-bit result `0xFFFFFFFE`, and bits 63:32 zero.
The result has bit 31 set, and it is not sign-extended. -/
theorem subsCarryPolarityBorrow_x0 :
    subsCarryPolarityBorrowAfter.readX .w64 0#5 = 0x00000000FFFFFFFE#64 := by
  decide

/-- X1 keeps all 64 bits: the instruction reads W1 and writes nothing to X1. -/
theorem subsCarryPolarityBorrow_x1 :
    subsCarryPolarityBorrowAfter.readX .w64 1#5 = 0xAAAAAAAA00000003#64 := by
  decide

/-- X2 keeps all 64 bits: the instruction reads W2 and writes nothing to X2. -/
theorem subsCarryPolarityBorrow_x2 :
    subsCarryPolarityBorrowAfter.readX .w64 2#5 = 0xBBBBBBBB00000005#64 := by
  decide

/-- The flags after the step are N=1 Z=0 C=0 V=0: all four differ from the flags before. -/
theorem subsCarryPolarityBorrow_nzcv :
    subsCarryPolarityBorrowAfter.nzcv = ⟨true, false, false, false⟩ := by
  decide

/-- The PC after the step is `0x1000 + 4`. -/
theorem subsCarryPolarityBorrow_pc : subsCarryPolarityBorrowAfter.pc = 0x1004#64 := by decide

/-- **The carry is not the borrow.** The outcome is not `subsCarryPolarityBorrowAfter`
with C replaced by the borrow, "W1 is below W2 as unsigned numbers". Here `3 < 5` is true,
so that state has C = 1, and the step gives C = 0. With the x86 polarity the step would
give that state and this statement would be false.

This statement follows from `subsCarryPolarityBorrow_passes`: the proof rewrites the step
with it and then compares two flag values. So it would hold with any other wrong flag in
that place, and it adds no evidence to `subsCarryPolarityBorrow_passes`. It is here to show
a reader what the wrong reading would give. -/
theorem subsCarryPolarityBorrow_not_x86 :
    subsCarryPolarityBorrow.initial.step ≠ .retired
      ⟨subsCarryPolarityBorrowAfter.setNZCV ⟨true, false,
          decide ((subsCarryPolarityBorrowBefore.readX .w32 1#5).toNat <
            (subsCarryPolarityBorrowBefore.readX .w32 2#5).toNat), false⟩,
        subsCarryPolarityBorrow.memory⟩ := by
  rw [show subsCarryPolarityBorrow.initial.step = _ from subsCarryPolarityBorrow_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.nzcv.c)
    (Outcome.retired.inj same)) (by decide)

end Silmaril.Machine.AArch64
