module

public import Silmaril.Machine.AArch64.State.Defs

/-!
# AArch64 instructions: the decoded form of the modelled A64 words

`Instr` is what `decode` (module `Silmaril.Machine.AArch64.Decode.Defs`) returns for an
A64 word it models: ADD, ADDS, SUB and SUBS (shifted register), CSEL and CSINV, ORR (shifted
register), B.cond, and RET. Each constructor keeps the fields the instruction page's Decode
section computes, plus the class-table fields that each page fixes: `op` and `S` (as
`setFlags`) for add/subtract, `op` and `op2` (as `CondSelOp`) for conditional select, `opc`
and `N` (as `LogicalShiftedOp`) for logical (shifted register). Fields are in assembly
order, with register numbers kept as the 5-bit `Reg` fields. One field is kept as it is in
the word and not as the Decode section computes it: B.cond keeps `imm19`, and the offset
`SignExtend{}(imm19::'00')` is computed when the instruction is executed (`branchOffset` in
`Silmaril.Machine.AArch64.Step.Defs`).

Sources (Arm A64 ISA XML 2026-09, Arm ARM DDI 0487 M.d):

* ADD, ADDS, SUB, SUBS (shifted register): `add_addsub_shift.xml`, `adds_addsub_shift.xml`,
  `sub_addsub_shift.xml`, `subs_addsub_shift.xml`; Arm ARM C6.2.6, C6.2.11, C6.2.458,
  C6.2.465.
* CSEL, CSINV: `csel.xml`, `csinv.xml`; Arm ARM C6.2.138, C6.2.142.
* ORR (shifted register): `orr_log_shift.xml`; Arm ARM C6.2.302.
* B.cond: `b_cond.xml`; Arm ARM C6.2.34.
* RET: `ret.xml`; Arm ARM C6.2.338.
* `ShiftType`: `shared_pseudocode.xml`, `ShiftType` and `DecodeShift`.

Aliases are disassembly names only and have no constructor: CMP (C6.2.97) is SUBS with
`Rd = 31`, CMN (C6.2.94) is ADDS with `Rd = 31`, NEG (C6.2.295) is SUB with `Rn = 31`,
NEGS (C6.2.296) is SUBS with `Rn = 31` and `Rd ≠ 31`, CINV (C6.2.87) and CSETM
(C6.2.140) are CSINV with conditions on `Rn`, `Rm` and `cond`, and MOV (register)
(C6.2.282) is ORR (shifted register) with `Rn = 31`, `shift = 00` and `imm6 = 000000`.

The fields of `addSubShifted` follow the arguments of sail-arm's shared execute function
`execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg` (`instrs64.sail:434`). The
fields of `condSelect` follow the arguments of
`execute_aarch64_instrs_integer_conditional_select` (`:10051`), with its
`(else_inv, else_inc)` folded into `CondSelOp`, of which only `(false, false)` = CSEL and
`(true, false)` = CSINV are modelled. The fields of `logicalShifted` follow the arguments
of `execute_aarch64_instrs_integer_logical_shiftedreg` (`:1757`), with its
`(op, invert, setflags)` folded into `LogicalShiftedOp`, of which only
`(LogicalOp_ORR, false, false)` = ORR is modelled. All three at revision
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`. The sail-arm licence (BSD 3-Clause Clear) is
retained in `NOTICES/sail-arm/LICENSE`. The fields of `bCond` are those of the word
(`b_cond.xml:31-55`), not the arguments of a Sail function.

This is a handwritten model. It follows the Arm text; it makes no claim of equivalence
with the ASL or with Sail.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-- Arm's `ShiftType` (`shared_pseudocode.xml`, `type ShiftType`), the shift applied to the
second source register. `DecodeShift` maps the 2-bit `shift` field to it: `00` LSL,
`01` LSR, `10` ASR, `11` ROR.

`.ror` is decoded for the logical (shifted register) class, of which ORR is modelled.
Add/subtract (shifted register) never decodes to it: its Decode section makes
`shift == '11'` UNDEFINED. -/
inductive ShiftType where
  /-- Logical shift left (`ShiftType_LSL`, `shift = 00`). -/
  | lsl
  /-- Logical shift right (`ShiftType_LSR`, `shift = 01`). -/
  | lsr
  /-- Arithmetic shift right (`ShiftType_ASR`, `shift = 10`). -/
  | asr
  /-- Rotate right (`ShiftType_ROR`, `shift = 11`); never produced for add/subtract. -/
  | ror
deriving DecidableEq, Repr

/-- Addition or subtraction, the `op` bit (bit 30) of the add/subtract (shifted register)
class: `0` for ADD and ADDS, `1` for SUB and SUBS (`encodingindex.xml`, class
`addsub_shift`). Sail calls it `sub_op`. -/
inductive AddSubOp where
  /-- ADD, ADDS (`op = 0`). -/
  | add
  /-- SUB, SUBS (`op = 1`): the second operand is inverted and the carry-in is 1. -/
  | sub
deriving DecidableEq, Repr

/-- The modelled conditional-select instructions, `op = 0` and `op = 1` with `S = 0` and
`op2 = 00` in the conditional select class (`encodingindex.xml`, class `condsel`). CSINC
and CSNEG (`op2 = 01`) are not modelled. In Sail's terms (`else_inv = op == 1`,
`else_inc = o2 == 1`), CSEL is `(false, false)` and CSINV is `(true, false)`. -/
inductive CondSelOp where
  /-- CSEL (`op = 0`, `op2 = 00`): `Rd = cond ? Rn : Rm`. -/
  | csel
  /-- CSINV (`op = 1`, `op2 = 00`): `Rd = cond ? Rn : NOT(Rm)`. -/
  | csinv
deriving DecidableEq, Repr

/-- The modelled instruction of the logical (shifted register) class
(`encodingindex.xml`, class `log_shift`): ORR, `opc = 01` and `N = 0`. The other seven
instructions of the class are not modelled: AND (`opc = 00`, `N = 0`), BIC (`00`, `1`), ORN
(`01`, `1`), EOR (`10`, `0`), EON (`10`, `1`), ANDS (`11`, `0`) and BICS (`11`, `1`).

This is not Arm's `LogicalOp` (`shared_pseudocode.xml:15708`), an enumeration of the three
values `LogicalOp_AND`, `LogicalOp_EOR` and `LogicalOp_ORR`. One value here stands for one
instruction page: in Sail's terms it folds `(op, invert, setflags)` into one value
(`invert = N == 1`, `setflags = opc == 11`), and ORR is `(LogicalOp_ORR, false, false)`. -/
inductive LogicalShiftedOp where
  /-- ORR (`opc = 01`, `N = 0`): `Rd = Rn OR ShiftReg(Rm, shift, amount)`. -/
  | orr
deriving DecidableEq, Repr

/-- A decoded A64 instruction of the modelled slice. Fields are in assembly order: for
example `ADDS W0, W0, W1` is `.addSubShifted .w32 .add true 0 0 1 .lsl 0`. -/
inductive Instr where
  /-- ADD, ADDS, SUB, SUBS (shifted register) (`add_addsub_shift.xml`,
  `adds_addsub_shift.xml`, `sub_addsub_shift.xml`, `subs_addsub_shift.xml`; Arm ARM
  C6.2.6, C6.2.11, C6.2.458, C6.2.465):
  `Rd = Rn op ShiftReg(Rm, shift, amount)`, setting NZCV when `setFlags` (the `S` bit).

  `w` is `datasize = 32 << UInt(sf)`. `amount` is `imm6` unchanged
  (`shift_amount = UInt(imm6)`). `decode` never produces `shift = .ror`, nor a 32-bit
  instruction with `amount ≥ 32`: both are UNDEFINED in the Decode section
  (`decode_addSubShifted_wellFormed` in `Silmaril.Machine.AArch64.Decode.Thms`).

  Aliases: CMP (C6.2.97) is SUBS with `rd = 31`, CMN (C6.2.94) is ADDS with `rd = 31`,
  NEG (C6.2.295) is SUB with `rn = 31`, NEGS (C6.2.296) is SUBS with `rn = 31` and
  `rd ≠ 31`. All three registers use `X{}`, so 31 is the zero register. -/
  | addSubShifted (w : Width) (op : AddSubOp) (setFlags : Bool) (rd rn rm : Reg)
      (shift : ShiftType) (amount : BitVec 6)
  /-- CSEL, CSINV (`csel.xml`, `csinv.xml`; Arm ARM C6.2.138, C6.2.142): if `cond` holds,
  `Rd = Rn`, otherwise `Rd = Rm` (CSEL) or `Rd = NOT(Rm)` (CSINV). `w` is
  `datasize = 32 << UInt(sf)`; `cond` is the 4-bit condition field unchanged.

  Aliases of CSINV: CINV (C6.2.87) when `rm ≠ 31`, `rn ≠ 31`, `cond` is not `111x` and
  `rn = rm`; CSETM (C6.2.140) when `rm = 31`, `rn = 31` and `cond` is not `111x`
  (`csinv.xml:30`, `:34`). All three registers use `X{}`, so 31 is the zero register. -/
  | condSelect (w : Width) (op : CondSelOp) (rd rn rm : Reg) (cond : BitVec 4)
  /-- ORR (shifted register) (`orr_log_shift.xml`; Arm ARM C6.2.302):
  `Rd = Rn OR ShiftReg(Rm, shift, amount)`. No flag is written.

  `w` is `datasize = 32 << UInt(sf)`. `amount` is `imm6` unchanged
  (`shift_amount = UInt(imm6)`). All four shifts are allowed, ROR too. `decode` never
  produces a 32-bit instruction with `amount ≥ 32`: that is UNDEFINED in the Decode section
  (`decode_logicalShifted_wellFormed` in `Silmaril.Machine.AArch64.Decode.Thms`).

  Alias: MOV (register) (C6.2.282) is ORR with `rn = 31`, `shift = .lsl` and `amount = 0`
  (`orr_log_shift.xml:31`); for example `MOV W0, W1` is `.logicalShifted .w32 .orr 0 31 1
  .lsl 0`. All three registers use `X{}`, so 31 is the zero register. -/
  | logicalShifted (w : Width) (op : LogicalShiftedOp) (rd rn rm : Reg)
      (shift : ShiftType) (amount : BitVec 6)
  /-- B.cond (`b_cond.xml`; Arm ARM C6.2.34): if `cond` holds, branch to the address of this
  instruction plus the offset; otherwise go on with the next instruction.

  `cond` is the 4-bit condition field unchanged. `imm19` is the field of the word, also
  unchanged: the offset is `imm19` times 4 as a signed number, `SignExtend{}(imm19::'00')`
  in the Decode section (`b_cond.xml:68`). For example `B.LT` to the address 16 bytes after
  the instruction is `.bCond 0b1011#4 4#19`. No register is read or written. -/
  | bCond (cond : BitVec 4) (imm19 : BitVec 19)
  /-- RET (`ret.xml`; Arm ARM C6.2.338): branch to the address in register `rn`, with a
  hint that this is a subroutine return. The assembler default is `RET X30`. `rn` is read
  with `X{}`, so 31 is the zero register. -/
  | ret (rn : Reg)
deriving DecidableEq, Repr

end Silmaril.Machine.AArch64
