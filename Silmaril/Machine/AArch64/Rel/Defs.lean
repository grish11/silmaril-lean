module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 written as rules: `ExecRel` for one instruction, `Step` for a whole step

Two relations, written as rules from the Arm text.

`ExecRel instr m o` means: executing the decoded instruction `instr` in the machine state
`m` ends with the outcome `o`. It is a second description of what one decoded instruction
does, written as rules from the Arm instruction pages. The first description is the
function `Instr.exec` of `Silmaril.Machine.AArch64.Step.Defs` (the runner).

`Step m o` means: one whole step of the machine in the state `m` ends with the outcome `o`.
A whole step is the fetch, the decoding, the guard at the last instruction address, and
the execution of the decoded instruction. It is a second description of `MState.step` of
the same module, which is the runner for a whole step.

Neither relation is defined by calling the runner. How far the descriptions are independent
of each other is said under "What is shared with the runner, and what is not" for `ExecRel`
and under "A whole step: `Step`" for `Step`.

`ExecRel` has one rule for each Arm page and for each way the page can go, twelve rules in
all:

* `ret`: RET.
* `add`, `adds`, `sub`, `subs`: ADD, ADDS, SUB and SUBS (shifted register).
* `cselHolds`, `cselElse`: CSEL when the condition holds, and when it does not.
* `csinvHolds`, `csinvElse`: CSINV, in the same two ways.
* `orr`: ORR (shifted register).
* `bCondTaken`, `bCondNotTaken`: B.cond when the condition holds and the branch is taken,
  and when it does not hold.

Every rule of `ExecRel` ends in `retired`, with the memory unchanged.

`Step` has four more rules, one for each way a step can end:

* `fetchFails`: no word could be fetched at the PC.
* `decodeRejects`: the fetched word is not decoded by the model.
* `lastAddress`: the PC is the last instruction address.
* `executes`: the decoded instruction is executed by a rule of `ExecRel`.

## Sources

Arm A64 ISA XML 2026-09 and Arm ARM DDI 0487 M.d. A rule of `ExecRel` is the Operation
section of its page, and then the PC. The quotations leave out the blank lines of the
pages. This section and the next five are about `ExecRel`; the sources of `Step` are in
the section "A whole step: `Step`".

The rules are stated for every `Instr`, also for the kinds that `decode` never gives
because a Decode section makes them UNDEFINED: an add or subtract with the shift ROR, and a
32-bit add, subtract or ORR with a shift amount of 32 or more
(`adds_addsub_shift.xml:112-113`, `orr_log_shift.xml:115`;
`decode_addSubShifted_wellFormed` and `decode_logicalShifted_wellFormed` in
`Silmaril.Machine.AArch64.Decode.Thms`). For those the rules follow the same lines of the
Operation section; Arm defines no behaviour for them. ORR with the shift ROR is not such a
kind: it is defined, and `decode` gives it.

**ADDS (shifted register)**, `adds_addsub_shift.xml:227-236` (Arm ARM C6.2.11):

```
let operand1 : bits(datasize) = X{datasize}(n);
let operand2 : bits(datasize) = ShiftReg{datasize}(m, shift_type, shift_amount);
var result : bits(datasize);
var nzcv : bits(4);
(result, nzcv) = AddWithCarry{datasize}(operand1, operand2, '0');
X{datasize}(d) = result;
PSTATE.[N,Z,C,V] = nzcv;
```

**ADD**, `add_addsub_shift.xml:213-219` (C6.2.6): the same with
`(result, -) = AddWithCarry{datasize}(operand1, operand2, '0');` and no flag write.
**SUBS**, `subs_addsub_shift.xml:231-240` (C6.2.465): as ADDS with
`let operand2 : bits(datasize) = NOT ShiftReg{datasize}(m, shift_type, shift_amount);` and
carry-in `'1'`. **SUB**, `sub_addsub_shift.xml:226-232` (C6.2.458): as SUBS with
`(result, -)` and no flag write.

**CSINV**, `csinv.xml:258-265` (C6.2.142):

```
var result : bits(datasize);
if ConditionHolds(condition) then
    result = X{datasize}(n);
else
    result = NOT X{datasize}(m);
end;
X{datasize}(d) = result;
```

**CSEL**, `csel.xml:241-248` (C6.2.138): the same with `result = X{datasize}(m);` in the
else branch.

**ORR (shifted register)**, `orr_log_shift.xml:229-233` (C6.2.302):

```
let operand1 : bits(datasize) = X{datasize}(n);
let operand2 : bits(datasize) = ShiftReg{datasize}(m, shift_type, shift_amount);
let result : bits(datasize) = operand1 OR operand2;
X{datasize}(d) = result;
```

**B.cond**, `b_cond.xml:167-172` (C6.2.34):

```
let branch_conditional : boolean = TRUE;
if ConditionHolds(condition) then
    BranchTo{64}(PC64() + offset, BranchType_DIR, branch_conditional);
else
    BranchNotTaken(BranchType_DIR, branch_conditional);
end;
```

Its Decode section (`b_cond.xml:68-69`) has
`let offset : bits(64) = SignExtend{}(imm19::'00');` and
`let condition : bits(4) = cond;`. The page says the same about the offset in words, at the
label of the assembler syntax (`b_cond.xml:160`; Arm ARM p. C6-1862): "encoded as "imm19"
times 4", an offset "from the address of this instruction". The rules follow the sentence;
see "B.cond: the target, and what is left out".

**RET**, `ret.xml:106-116` (C6.2.338):

```
var target : bits(64) = X{}(n);
if IsFeatureImplemented(FEAT_GCS) && GCSPCREnabled(PSTATE.EL) then
    target = LoadCheckGCSRecord(target, GCSInstType_PRET);
    SetCurrentGCSPointer(GetCurrentGCSPointer() + 8);
end;
// Value in BTypeNext will be used to set PSTATE.BTYPE
BTypeNext = '00';
let branch_conditional : boolean = FALSE;
BranchTo{64}(target, BranchType_RET, branch_conditional);
```

The functions these pages call, all in `shared_pseudocode.xml`:

* `X{}`, `20846-20868`: the register accessor. Register 31 is the zero register: the
  getter has `return Zeros{rw};` for it, and the setter writes
  `_R[[n]] = ZeroExtend{64}(value);` only `if n != 31`. So a 32-bit write clears bits 63:32
  (Arm ARM C1.2.6.1, p. C1-351). Here: `State.readX`, `State.writeX`.
* `ShiftReg`, `20910-20920`: the second operand, shifted. Here: `shiftReg`.
* `AddWithCarry`, `41060-41070`: the sum and the four flags. Here: `Spec.addWithCarry`.
* `ConditionHolds`, `43924-43946`: the condition test. Here: `Spec.condHolds`, which is the
  table of Arm ARM C1.2.4 (see the next section).
* `BranchTo`, `43544-43568`, and `AArch64_BranchAddr`, `41108-41119`: the PC of a RET and
  of a B.cond that is taken (see "RET: what is left out" and "B.cond: the target, and what
  is left out").
* `PC64`, `20802-20805`: `return _PC;`, the address of the B.cond itself. Here:
  `m.core.pc`.
* `BranchNotTaken`, `47674-47681`: called by a B.cond that is not taken. It changes no
  state of the model.

## What is shared with the runner, and what is not

**Shared.** `State.readX`, `State.writeX`, `State.setPC`, `State.setNZCV` and `shiftReg`.
These have no second version: the rules and the runner use the same five functions. A
mistake in one of them would be in both descriptions. The `OR` of ORR is shared as well: it
is `|||` on bit vectors in the rule `orr` and in the runner. So nothing in the rule `orr`
has a second version. `Step` shares three more pieces with the runner: `fetch`, `decode`
and `lastInstrAddress` (section "A whole step: `Step`").

**Not shared.** The flags, the conditions and the value of the branch offset.

* The rules use `Spec.addWithCarry`. It is Arm's `AddWithCarry` over whole numbers
  (`shared_pseudocode.xml:41060-41070`), with N and Z stated by their meaning in Arm ARM
  B1.3; see `Silmaril.Machine.AArch64.Flags.Defs`. The runner uses `addWithCarry`, which
  computes the flags with bit formulas.
* The rules use `Spec.condHolds`. It is the table of condition codes, Arm ARM C1.2.4,
  Table C1-1, p. C1-350. The instruction pages call `ConditionHolds`
  (`shared_pseudocode.xml:43924-43946`), and the runner uses `condHolds`, which follows
  that pseudocode. So for a condition the rules follow the table, not the function the page
  names.
* The rule `bCondTaken` uses `Spec.branchOffset`: `imm19`, read as a signed number, times
  4, as a whole number. It is the page's sentence "encoded as "imm19" times 4"
  (`b_cond.xml:160`). The runner uses `branchOffset`, which follows the Decode line
  `SignExtend{}(imm19::'00')` (`b_cond.xml:68`) with bits. So for the offset the rules
  follow the sentence, not the pseudocode. Only the value of the offset has a second
  version. The address it is added to, `m.core.pc`, and the 64-bit addition are the same in
  `bCondTaken` and in the runner; `blt_taken_rejects_next_base` of
  `Silmaril.Machine.AArch64.Rel.Examples.Thms` is the example about that address.

**How independent the two descriptions are.** Less than two separately written texts. The
outcome of each rule is the same expression as the equation for the runner in
`Silmaril.Machine.AArch64.Step.Thms` (`Instr.exec_ret`, `Instr.exec_add` and the others),
with `Spec.addWithCarry` in the place of `addWithCarry`; the select rules are the two
branches of `Instr.exec_csel` and `Instr.exec_csinv`; the two B.cond rules are the two
branches of `Instr.exec_bCond`, with `Spec.branchOffset` in the place of `branchOffset`;
and the rule `orr` is `Instr.exec_orr` unchanged. Both were written from the same Arm
lines. A reading mistake made the same way in both, such as swapped operands, would be in
both and the agreement theorem would not show it. The worked examples of
`Silmaril.Machine.AArch64.Rel.Examples.Thms`, with values computed by hand, are the
evidence against such a mistake.

## Agreement with the runner

`ExecRel.iff_exec` in `Silmaril.Machine.AArch64.Rel.Thms`: `ExecRel instr m o` holds
exactly when `Instr.exec instr m` is `o`.

The agreement theorem adds no new arithmetic evidence beyond `addWithCarry_eq_spec_of_pos`
and `condHolds_eq_spec` of `Silmaril.Machine.AArch64.Flags.Thms` and `branchOffset_eq_spec`
of `Silmaril.Machine.AArch64.Step.Thms`. It shows that the rules and the runner put the
pieces together in the same way: which registers are read, whether the second operand is
inverted, what the carry-in is, whether the flags are written, which branch a select
takes, whether a conditional branch is taken, and what the PC becomes. For ORR it shows no
more than that the rule and the runner are the same expression.

Agreement does **not** show:

* **The decoder.** Both sides take a decoded `Instr`. Whether a word decodes to the right
  `Instr` is no part of it.
* **Anything about hardware.** Both sides are written by hand from the Arm text.

## The PC

The Operation sections of the seven pages that do not branch do not mention the PC. Their
nine rules give `PC + 4`, added on 64 bits: `address_of_next_instruction =
address_of_current_instruction + size_of_executed_instruction` (Arm ARM D7.2.1,
p. D7-7640). So does the rule `bCondNotTaken`: a branch that is not taken does not set the
PC. The other two rules set the PC: `ret` to the register value, and `bCondTaken` to the
address of the instruction plus the offset.

At `lastInstrAddress` (`0xFFFF_FFFF_FFFF_FFFC`) the sum `PC + 4` wraps to 0, where Arm says
the PC "becomes UNKNOWN" (Arm ARM D7.2.1, p. D7-7640). The rules of `ExecRel` have this
case too, as `Instr.exec` has. The guard for that address is no part of the rules of
`ExecRel`. It is the rule `lastAddress` of `Step`, as in the runner it is in `MState.step`:
neither executes an instruction there.

## RET: what is left out

`BranchTo` (`shared_pseudocode.xml:43544-43568`) computes
`let target_vaddress : bits(64) = AArch64_BranchAddr(target[63:0], PSTATE.EL);` and ends
with `_PC = target_vaddress;`. The rule `ret` keeps that much: the PC becomes `X{}(n)`.

Left out, as under "Not modelled" in `Silmaril.Machine.AArch64.Step.Defs`:

* the Guarded Control Stack block (FEAT_GCS), `ret.xml:107-110`;
* `BTypeNext`, `ret.xml:113`;
* in `BranchTo`: `Hint_Branch` (`shared_pseudocode.xml:43546`), `BRBEBranch`
  (`43553-43558`) and `SPEBranch` (`43561-43563`).

Address tagging is taken to be off. `AArch64_BranchAddr`
(`shared_pseudocode.xml:41108-41119`) returns the address unchanged when `msbit == 63`.
With address tagging on for instruction addresses, bits 63:56 of the PC are not taken from
the register (Arm ARM D8.8.2). See "Assumptions" in `Silmaril.Machine.AArch64.Step.Defs`.

## B.cond: the target, and what is left out

**The target.** The page computes `PC64() + offset`. `PC64` is `return _PC;`
(`shared_pseudocode.xml:20802-20805`), so the base is the address of the B.cond itself, not
of the next instruction. The rule `bCondTaken` gives `PC + Spec.branchOffset imm19`, added
on 64 bits. A `BitVec` addition wraps, as the page's addition on `bits(64)` does. Arm's
sentence that the PC "becomes UNKNOWN" (Arm ARM D7.2.1, p. D7-7640) is about "the address
calculation performed after executing an instruction", the `+ 4` of sequential execution,
not about a branch target. The rule wraps the target and makes no further claim. The offset
is a multiple of 4, so the target is aligned when the PC is.

**Not taken.** `BranchNotTaken` (`shared_pseudocode.xml:47674-47681`) is, in full,
`let branchtaken : boolean = FALSE;`, a call of `SPEBranch` under
`if IsFeatureImplemented(FEAT_SPE)`, and `return;`. FEAT_SPE is not in Armv8.0, and the
call changes no state of the model. So the rule `bCondNotTaken` changes the PC only, to
`PC + 4`.

**Nothing else changes.** Neither branch of the page writes a register, a flag or memory.

Left out in `bCondTaken`, as for RET: `Hint_Branch`, `BRBEBranch` and `SPEBranch` in
`BranchTo`, and address tagging is taken to be off.

## A whole step: `Step`

`Step m o` has four rules. They follow the five steps listed under "One step" in
`Silmaril.Machine.AArch64.Step.Defs`; the rule `fetchFails` covers the first two.

1. `fetchFails`: `fetch` gives no word at the PC. The outcome is `fetchFault`. `fetch`
   fails when PC bits `[1:0]` are not `00`, or when the read of four bytes at the PC with
   execute permission fails.
2. `decodeRejects`: a word is fetched and `decode` gives `none` for it. The outcome is
   `unsupported word`.
3. `lastAddress`: a word is fetched and the PC is `lastInstrAddress`
   (`0xFFFF_FFFF_FFFF_FFFC`). The outcome is `unsupported word`.
4. `executes`: a word is fetched, it decodes to `instr`, the PC is not `lastInstrAddress`,
   and `ExecRel instr m o` holds. The outcome is `o`.

**The Arm lines.**

* `fetchFails`, a misaligned PC. `AArch64_CheckPCAlignment`,
  `shared_pseudocode.xml:11346-11353`:

  ```
  let pc : bits(64) = ThisInstrAddr{}();
  if pc[1:0] != '00' then
      AArch64_PCAlignmentFault();
  end;
  ```

  R_QCCWG: "If bits [1:0] of the PC are not 0b00, there is a misaligned PC." R_SJLDM: "The
  execution of an instruction with a misaligned PC generates a synchronous PC Alignment
  exception on that instruction." (Arm ARM D1.4.10.1, p. D1-7258.)
* `fetchFails`, the read fails. "A64 instructions have a fixed length of 32 bits and are
  always little-endian." (Arm ARM B2.9.2, p. B2-316.) Of the three permissions of a region
  the model's fetch tests execute only: the `AccessType_IFETCH` branch of
  `AArch64_S1CheckPermissions`, `shared_pseudocode.xml:26476-26488`, faults when
  `s1perms.x == '0'`, and does not test read permission. That branch has two more causes
  of a fault that the model does not have: a permission overlay and Device memory. In Arm
  the alignment check comes first: the list of Arm ARM D1.4.5.6, R_ZFGJP (pp. D1-7230 to
  D1-7231), has "PC alignment fault exception" at priority 6 and "Instruction Abort
  exceptions, including exceptions generated by an MMU fault for the translation of an
  instruction fetch, that are not covered by priorities 9 or 11" at priority 8. The model
  merges the two exceptions into the one outcome `fetchFault` (see "What is merged:
  `fetchFault`" in `Silmaril.Machine.AArch64.Step.Defs`), so the rule has one premise for
  both, and no statement about `Step` shows which check came first.
* `decodeRejects`. "An attempt to execute an unallocated instruction is UNDEFINED, unless
  the behavior is otherwise defined in this Manual." (Arm ARM C1.1, p. C1-347.) `decode`
  also gives `none` for allocated instructions outside the modelled slice. So `unsupported`
  is wider than UNDEFINED, and it is no claim about hardware.
* `lastAddress`. "If the address calculation performed after executing an instruction
  overflows 0xFFFF_FFFF_FFFF_FFFF, the program counter becomes UNKNOWN." (Arm ARM D7.2.1,
  p. D7-7640.) The model makes no claim at that PC. This is wider than what Arm leaves
  open: for an instruction that does not branch Arm makes only the PC UNKNOWN, and RET and
  a B.cond that is taken set the PC themselves (see "The last instruction address" in
  `Silmaril.Machine.AArch64.Step.Defs`).
* `executes`. The Operation section of the instruction's page, through `ExecRel`.

**Rules 2 and 3 overlap.** `lastAddress` has no premise about `decode`. At
`lastInstrAddress` a fetched word gives `unsupported word` whether or not it decodes. When
the word there does not decode, `decodeRejects` and `lastAddress` both apply, and they give
the same outcome. So the rules still allow exactly one outcome in every state
(`Step.unique` and `Step.of_step` in `Silmaril.Machine.AArch64.Rel.Thms`).

**Shared with the runner.** `fetch`, `decode` and `lastInstrAddress`, and through `ExecRel`
its five functions `State.readX`, `State.writeX`, `State.setPC`, `State.setNZCV` and
`shiftReg`, and the `|||` of ORR. None of them has a second version. A mistake in a shared
piece is in both the rules and the runner: for example a word that `decode` takes for the
wrong instruction, or a wrong permission test in `fetch`.

**No instruction behaviour is added.** What an instruction does is in `ExecRel` alone. The
rule `executes` passes the outcome of `ExecRel` on. `Step` adds the three ways a step ends
without executing an instruction, and the conditions under which one is executed.

**How independent `Step` is of the runner.** Less than `ExecRel` is. The premises of the
four rules are the hypotheses of four statements about the runner in
`Silmaril.Machine.AArch64.Step.Thms`: `MState.step_fetchFault`,
`MState.step_unsupported_of_decode_none`, `MState.step_unsupported_of_last_address` and
`MState.step_of_fetch_decode`, with `ExecRel` in the place of `Instr.exec` in the last.
Nothing in `Step` is computed in a second way: the flags, the conditions and the value of
the branch offset, where the two descriptions differ, are inside `ExecRel`. What `Step`
states by itself is which of the four ways a step ends under which conditions, and with
which word.

**Agreement.** `Step.iff_step` in `Silmaril.Machine.AArch64.Rel.Thms`: `Step m o` holds
exactly when `MState.step m` is `o`. It shows that the rules and the runner put fetch,
decode, the guard and execute together in the same way. It does not check the shared
pieces, and it says nothing about hardware.

## Compared with sail-arm

The rules were compared with sail-arm at revision
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`, file `instrs64.sail`:

* `ret`: branch to register, `3721-3775`;
* `add`, `adds`, `sub`, `subs`: add/subtract (shifted register), `434-451`;
* `cselHolds`, `cselElse`, `csinvHolds`, `csinvElse`: conditional select, `10051-10073`;
* `orr`: logical (shifted register), `1753-1780`, with the ORR decode clause `2139-2188`,
  whose pattern fixes `opc = 01` and `N = 0` and which then gives `LogicalOp_ORR`,
  `invert = false` and `setflags = false`;
* `bCondTaken`, `bCondNotTaken`: conditional branch, `2663-2672`, with its decode clause
  `2674-2680` for the offset; `BranchNotTaken`, `v8_base.sail:35676-35685`.

No difference in the modelled behaviour was found. Sail's add/subtract clause writes the
flags before the register and the XML writes the register first; the two writes do not
affect each other. Sail's conditional branch reads the PC with `PC_read()`, where the XML
has `PC64()`. The rules were written from the XML, not from Sail.

The parts of a step in the premises of `Step` were compared with sail-arm's `__FetchInstr`
(`fetch.sail:194-206`) and `__InstructionExecute` (`fetch.sail:281-341`) at the same
revision; the attribution for that order is in `Silmaril.Machine.AArch64.Step.Defs`. Sail
has no counterpart of the rule `lastAddress`: after an instruction that did not branch it
adds the instruction length to the PC on 64 bits (`fetch.sail:331-333`).

This is a handwritten model. It follows the Arm text; it makes no claim of equivalence
with the ASL or with Sail.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-- `ExecRel instr m o`: executing the decoded instruction `instr` in the state `m` ends
with the outcome `o`. One rule for each Arm page and for each way the page can go.

All registers are read and written with `X{}` (`State.readX`, `State.writeX`): 31 is the
zero register, and a 32-bit write clears bits 63:32 (`shared_pseudocode.xml:20846-20868`;
Arm ARM C1.2.6.1, p. C1-351). Operands and flags are read from the incoming state `m`.
The nine rules for instructions that do not branch, and `bCondNotTaken`, give `PC + 4`,
added on 64 bits (Arm ARM D7.2.1, p. D7-7640). The Arm lines are quoted in the module
documentation. -/
inductive ExecRel : Instr → MState → Outcome → Prop where
  /-- RET, `ret.xml:106-116` (Arm ARM C6.2.338): the PC becomes the 64-bit value of register
  `rn`, and nothing else changes. The target is `X{}(n)`; `BranchTo`
  (`shared_pseudocode.xml:43544-43568`) puts it in the PC. Address tagging is taken to be
  off. The GCS block, `BTypeNext`, and the `Hint_Branch`, `BRBEBranch` and `SPEBranch` calls
  of `BranchTo` are left out (module documentation). -/
  | ret (m : MState) (rn : Reg) :
      ExecRel (.ret rn) m (.retired ⟨m.core.setPC (m.core.readX .w64 rn), m.memory⟩)
  /-- ADD (shifted register), `add_addsub_shift.xml:213-219` (Arm ARM C6.2.6): `rd` gets the
  result of `AddWithCarry(Rn, ShiftReg(Rm), '0')`, the flags stay, and the PC advances
  by 4. -/
  | add (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.addSubShifted w .add false rd rn rm shift amount) m
        (.retired ⟨(m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
          (shiftReg m.core w rm shift amount.toNat) false).1).setPC (m.core.pc + 4), m.memory⟩)
  /-- ADDS (shifted register), `adds_addsub_shift.xml:227-236` (Arm ARM C6.2.11): as ADD,
  and the flags become the four flags of the same `AddWithCarry`. The page writes the
  register first and the flags second. -/
  | adds (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.addSubShifted w .add true rd rn rm shift amount) m
        (.retired ⟨((m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
            (shiftReg m.core w rm shift amount.toNat) false).1).setNZCV
          (Spec.addWithCarry (m.core.readX w rn)
            (shiftReg m.core w rm shift amount.toNat) false).2).setPC (m.core.pc + 4), m.memory⟩)
  /-- SUB (shifted register), `sub_addsub_shift.xml:226-232` (Arm ARM C6.2.458): `rd` gets
  the result of `AddWithCarry(Rn, NOT ShiftReg(Rm), '1')`, the flags stay, and the PC
  advances by 4. The second operand is inverted and the carry-in is 1. -/
  | sub (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.addSubShifted w .sub false rd rn rm shift amount) m
        (.retired ⟨(m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
          (~~~shiftReg m.core w rm shift amount.toNat) true).1).setPC (m.core.pc + 4), m.memory⟩)
  /-- SUBS (shifted register), `subs_addsub_shift.xml:231-240` (Arm ARM C6.2.465): as SUB,
  and the flags become the four flags of the same `AddWithCarry`. CMP is this rule with
  `rd = 31`: the write to the zero register changes nothing. -/
  | subs (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.addSubShifted w .sub true rd rn rm shift amount) m
        (.retired ⟨((m.core.writeX w rd (Spec.addWithCarry (m.core.readX w rn)
            (~~~shiftReg m.core w rm shift amount.toNat) true).1).setNZCV
          (Spec.addWithCarry (m.core.readX w rn)
            (~~~shiftReg m.core w rm shift amount.toNat) true).2).setPC (m.core.pc + 4), m.memory⟩)
  /-- CSEL, `csel.xml:241-248` (Arm ARM C6.2.138), the `then` branch: if the condition holds
  on the incoming flags, `rd` gets the value of `rn`, and the PC advances by 4. The
  condition is read from Arm ARM C1.2.4, Table C1-1, p. C1-350. -/
  | cselHolds {m : MState} {cond : BitVec 4} (w : Width) (rd rn rm : Reg)
      (holds : Spec.condHolds cond m.core.nzcv = true) :
      ExecRel (.condSelect w .csel rd rn rm cond) m
        (.retired ⟨(m.core.writeX w rd (m.core.readX w rn)).setPC (m.core.pc + 4), m.memory⟩)
  /-- CSEL, `csel.xml:241-248` (Arm ARM C6.2.138), the `else` branch: if the condition does
  not hold on the incoming flags, `rd` gets the value of `rm`, and the PC advances by 4. -/
  | cselElse {m : MState} {cond : BitVec 4} (w : Width) (rd rn rm : Reg)
      (fails : Spec.condHolds cond m.core.nzcv = false) :
      ExecRel (.condSelect w .csel rd rn rm cond) m
        (.retired ⟨(m.core.writeX w rd (m.core.readX w rm)).setPC (m.core.pc + 4), m.memory⟩)
  /-- CSINV, `csinv.xml:258-265` (Arm ARM C6.2.142), the `then` branch: if the condition
  holds on the incoming flags, `rd` gets the value of `rn`, and the PC advances by 4. This
  branch is the same as that of CSEL. -/
  | csinvHolds {m : MState} {cond : BitVec 4} (w : Width) (rd rn rm : Reg)
      (holds : Spec.condHolds cond m.core.nzcv = true) :
      ExecRel (.condSelect w .csinv rd rn rm cond) m
        (.retired ⟨(m.core.writeX w rd (m.core.readX w rn)).setPC (m.core.pc + 4), m.memory⟩)
  /-- CSINV, `csinv.xml:258-265` (Arm ARM C6.2.142), the `else` branch: if the condition
  does not hold on the incoming flags, `rd` gets `NOT` of the value of `rm`, every bit
  inverted at the data size, and the PC advances by 4. -/
  | csinvElse {m : MState} {cond : BitVec 4} (w : Width) (rd rn rm : Reg)
      (fails : Spec.condHolds cond m.core.nzcv = false) :
      ExecRel (.condSelect w .csinv rd rn rm cond) m
        (.retired ⟨(m.core.writeX w rd (~~~(m.core.readX w rm))).setPC (m.core.pc + 4),
          m.memory⟩)
  /-- ORR (shifted register), `orr_log_shift.xml:229-233` (Arm ARM C6.2.302): `rd` gets
  `Rn OR ShiftReg(Rm)`, the bitwise OR at the data size, the flags stay, and the PC
  advances by 4. All four shifts are allowed, ROR too. MOV (register) is this rule with
  `rn = 31`, `shift = .lsl` and `amount = 0`: the first operand is the zero register. -/
  | orr (m : MState) (w : Width) (rd rn rm : Reg) (shift : ShiftType) (amount : BitVec 6) :
      ExecRel (.logicalShifted w .orr rd rn rm shift amount) m
        (.retired ⟨(m.core.writeX w rd (m.core.readX w rn |||
          shiftReg m.core w rm shift amount.toNat)).setPC (m.core.pc + 4), m.memory⟩)
  /-- B.cond, `b_cond.xml:167-172` (Arm ARM C6.2.34), the `then` branch: if the condition
  holds on the incoming flags, the PC becomes the address of this instruction plus the
  offset, and nothing else changes. The offset is `imm19` times 4, with `imm19` read as a
  signed number (`b_cond.xml:160`; `Spec.branchOffset`). The sum is on 64 bits and wraps.
  The condition is read from Arm ARM C1.2.4, Table C1-1, p. C1-350. `BranchTo`
  (`shared_pseudocode.xml:43544-43568`) puts the target in the PC; address tagging is taken
  to be off, and its `Hint_Branch`, `BRBEBranch` and `SPEBranch` calls are left out (module
  documentation). -/
  | bCondTaken {m : MState} {cond : BitVec 4} (imm19 : BitVec 19)
      (holds : Spec.condHolds cond m.core.nzcv = true) :
      ExecRel (.bCond cond imm19) m
        (.retired ⟨m.core.setPC (m.core.pc + Spec.branchOffset imm19), m.memory⟩)
  /-- B.cond, `b_cond.xml:167-172` (Arm ARM C6.2.34), the `else` branch: if the condition
  does not hold on the incoming flags, the PC advances by 4 and nothing else changes.
  `BranchNotTaken` (`shared_pseudocode.xml:47674-47681`) changes no state of the model, so
  the PC is that of an instruction that does not branch (Arm ARM D7.2.1, p. D7-7640). The
  offset is not used. -/
  | bCondNotTaken {m : MState} {cond : BitVec 4} (imm19 : BitVec 19)
      (fails : Spec.condHolds cond m.core.nzcv = false) :
      ExecRel (.bCond cond imm19) m (.retired ⟨m.core.setPC (m.core.pc + 4), m.memory⟩)

/-- `Step m o`: one whole step of the machine in the state `m` ends with the outcome `o`.
Four rules, one for each way a step can end: no word is fetched, the word is not decoded,
the PC is the last instruction address, or the decoded instruction is executed by a rule
of `ExecRel`.

The rules use `fetch`, `decode`, `lastInstrAddress` and `ExecRel`. They are not defined by
calling the runner. The Arm lines are quoted in the module documentation, section "A whole
step: `Step`". -/
inductive Step : MState → Outcome → Prop where
  /-- The fetch at the PC fails: the outcome is `fetchFault`. `fetch` fails when PC bits
  `[1:0]` are not `00` (`AArch64_CheckPCAlignment`, `shared_pseudocode.xml:11346-11353`;
  R_QCCWG and R_SJLDM, Arm ARM D1.4.10.1, p. D1-7258), or when the read of four bytes at the
  PC, little-endian and with execute permission, fails (Arm ARM B2.9.2, p. B2-316;
  `shared_pseudocode.xml:26476-26488`). Arm has two exceptions here, the PC Alignment
  exception and the Instruction Abort, and checks the alignment first (Arm ARM D1.4.5.6,
  R_ZFGJP, pp. D1-7230 to D1-7231: priority 6 before priority 8). The model merges them
  into `fetchFault`, so this rule does not show which of the two it was. -/
  | fetchFails {m : MState} (failed : fetch m.memory m.core.pc = none) : Step m .fetchFault
  /-- A word is fetched and `decode` gives `none` for it: the outcome is `unsupported word`,
  and the model makes no claim about the step. "An attempt to execute an unallocated
  instruction is UNDEFINED, unless the behavior is otherwise defined in this Manual." (Arm
  ARM C1.1, p. C1-347.) `decode` also gives `none` for allocated instructions outside the
  modelled slice, so `unsupported` is wider than UNDEFINED and is no claim about
  hardware. -/
  | decodeRejects {m : MState} {word : BitVec 32}
      (fetched : fetch m.memory m.core.pc = some word) (rejected : decode word = none) :
      Step m (.unsupported word)
  /-- A word is fetched and the PC is `lastInstrAddress` (`0xFFFF_FFFF_FFFF_FFFC`): the
  outcome is `unsupported word`. "If the address calculation performed after executing an
  instruction overflows 0xFFFF_FFFF_FFFF_FFFF, the program counter becomes UNKNOWN." (Arm
  ARM D7.2.1, p. D7-7640.) The model makes no claim there, which is wider than what Arm
  leaves open (see "The last instruction address" in `Silmaril.Machine.AArch64.Step.Defs`).

  The rule has no premise about `decode`, on purpose: at this PC a fetched word gives
  `unsupported word` whether or not it decodes. When the word does not decode,
  `decodeRejects` applies as well, and the two rules give the same outcome. -/
  | lastAddress {m : MState} {word : BitVec 32}
      (fetched : fetch m.memory m.core.pc = some word) (last : m.core.pc = lastInstrAddress) :
      Step m (.unsupported word)
  /-- A word is fetched, it decodes to `instr`, and the PC is not `lastInstrAddress`: the
  outcome is the one that a rule of `ExecRel` gives for `instr` in the same state. That is
  the Operation section of the instruction's Arm page, and then the PC; the Arm lines are at
  the rules of `ExecRel`. This rule adds no instruction behaviour. -/
  | executes {m : MState} {word : BitVec 32} {instr : Instr} {o : Outcome}
      (fetched : fetch m.memory m.core.pc = some word) (decoded : decode word = some instr)
      (notLast : m.core.pc ≠ lastInstrAddress) (rule : ExecRel instr m o) : Step m o

end Silmaril.Machine.AArch64
