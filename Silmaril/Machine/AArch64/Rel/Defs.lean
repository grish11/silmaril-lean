module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 execute, written as rules: `ExecRel`

`ExecRel instr m o` means: executing the decoded instruction `instr` in the machine state
`m` ends with the outcome `o`. It is a second description of what one decoded instruction
does, written as rules from the Arm instruction pages. The first description is the
function `Instr.exec` of `Silmaril.Machine.AArch64.Step.Defs` (the runner). The rules are
not defined by calling the runner. How far the two descriptions are independent of each
other is said under "What is shared with the runner, and what is not".

There is one rule for each Arm page and for each way the page can go, nine rules in all:

* `ret`: RET.
* `add`, `adds`, `sub`, `subs`: ADD, ADDS, SUB and SUBS (shifted register).
* `cselHolds`, `cselElse`: CSEL when the condition holds, and when it does not.
* `csinvHolds`, `csinvElse`: CSINV, in the same two ways.

Every rule ends in `retired`, with the memory unchanged.

## Sources

Arm A64 ISA XML 2026-09 and Arm ARM DDI 0487 M.d. A rule is the Operation section of its
page, and then the PC. The quotations leave out the blank lines of the pages.

The rules are stated for every `Instr`, also for the two kinds that `decode` never gives
because the Decode section of the add/subtract pages makes them UNDEFINED
(`adds_addsub_shift.xml:112-113`): the shift ROR, and a 32-bit instruction with a shift
amount of 32 or more (`decode_addSubShifted_wellFormed` in
`Silmaril.Machine.AArch64.Decode.Thms`). For those the rules follow the same lines of the
Operation section; Arm defines no behaviour for them.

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
* `BranchTo`, `43544-43568`, and `AArch64_BranchAddr`, `41108-41119`: the PC of a RET (see
  "RET: what is left out").

## What is shared with the runner, and what is not

**Shared.** `State.readX`, `State.writeX`, `State.setPC`, `State.setNZCV` and `shiftReg`.
These have no second version: the rules and the runner use the same five functions. A
mistake in one of them would be in both descriptions.

**Not shared.** The flags and the conditions.

* The rules use `Spec.addWithCarry`. It is Arm's `AddWithCarry` over whole numbers
  (`shared_pseudocode.xml:41060-41070`), with N and Z stated by their meaning in Arm ARM
  B1.3; see `Silmaril.Machine.AArch64.Flags.Defs`. The runner uses `addWithCarry`, which
  computes the flags with bit formulas.
* The rules use `Spec.condHolds`. It is the table of condition codes, Arm ARM C1.2.4,
  Table C1-1, p. C1-350. The instruction pages call `ConditionHolds`
  (`shared_pseudocode.xml:43924-43946`), and the runner uses `condHolds`, which follows
  that pseudocode. So for a condition the rules follow the table, not the function the page
  names.

**How independent the two descriptions are.** Less than two separately written texts. The
outcome of each rule is the same expression as the equation for the runner in
`Silmaril.Machine.AArch64.Step.Thms` (`Instr.exec_ret`, `Instr.exec_add` and the others),
with `Spec.addWithCarry` in the place of `addWithCarry`; the select rules are the two
branches of `Instr.exec_csel` and `Instr.exec_csinv`. Both were written from the same Arm
lines. A reading mistake made the same way in both, such as swapped operands, would be in
both and the agreement theorem would not show it. The worked examples of
`Silmaril.Machine.AArch64.Rel.Examples.Thms`, with values computed by hand, are the
evidence against such a mistake.

## Agreement with the runner

`ExecRel.iff_exec` in `Silmaril.Machine.AArch64.Rel.Thms`: `ExecRel instr m o` holds
exactly when `Instr.exec instr m` is `o`.

The agreement theorem adds no new arithmetic evidence beyond `addWithCarry_eq_spec_of_pos`
and `condHolds_eq_spec` of `Silmaril.Machine.AArch64.Flags.Thms`. It shows that the rules
and the runner put the pieces together in the same way: which registers are read, whether
the second operand is inverted, what the carry-in is, whether the flags are written, which
branch a select takes, and what the PC becomes.

Agreement does **not** show:

* **The decoder.** Both sides take a decoded `Instr`. Whether a word decodes to the right
  `Instr` is no part of it.
* **Anything about hardware.** Both sides are written by hand from the Arm text.

## The PC

The Operation sections of the six pages that do not branch do not mention the PC. Eight
rules give `PC + 4`, added on 64 bits: `address_of_next_instruction =
address_of_current_instruction + size_of_executed_instruction` (Arm ARM D7.2.1,
p. D7-7640). The ninth, `ret`, sets the PC to the register value.

At `lastInstrAddress` (`0xFFFF_FFFF_FFFF_FFFC`) the sum `PC + 4` wraps to 0, where Arm says
the PC "becomes UNKNOWN" (Arm ARM D7.2.1, p. D7-7640). The rules have this case too, as
`Instr.exec` has. The guard for that address is in `MState.step`, which does not execute
an instruction there; it is no part of these rules.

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

## Compared with sail-arm

The rules were compared with sail-arm at revision
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`, file `instrs64.sail`:

* `ret`: branch to register, `3721-3775`;
* `add`, `adds`, `sub`, `subs`: add/subtract (shifted register), `434-451`;
* `cselHolds`, `cselElse`, `csinvHolds`, `csinvElse`: conditional select, `10051-10073`.

No difference in the modelled behaviour was found. Sail's add/subtract clause writes the
flags before the register and the XML writes the register first; the two writes do not
affect each other. The rules were written from the XML, not from Sail.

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
The eight rules that do not branch give `PC + 4`, added on 64 bits (Arm ARM D7.2.1,
p. D7-7640). The Arm lines are quoted in the module documentation. -/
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

end Silmaril.Machine.AArch64
