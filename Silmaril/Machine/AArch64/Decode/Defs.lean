module

public import Silmaril.Machine.AArch64.Instr.Defs

/-!
# AArch64 decoder for the modelled slice

`decode` maps a 32-bit A64 word (Arm ARM B2.9.2: "A64 instructions have a fixed length of
32 bits") to an `Instr`, or to `none`. It works in two levels, as the A64 encoding index
does (Arm ARM C4.1): first the group, from the top-level field `op1 [28:25]` (p. C4-558),
then the class inside the group. There are four groups and eleven encoding classes, in
the nine items below: the three load/store register (immediate) classes are one item.

**Data Processing – Register**, `op1 = x101` (`decodeDataProcReg`; p. C4-821):

1. **Add/subtract (shifted register)**, `[28:24] = 01011` and `[21] = 0`: ADD, ADDS, SUB,
   SUBS, all eight `(sf, op, S)` rows (class `addsub_shift`,
   `encodingindex.xml:90094-90210`).
2. **Logical (shifted register)**, `[28:24] = 01010`: ORR only (class `log_shift`,
   `encodingindex.xml:92163-92332`).
3. **Conditional select**, `[28:21] = 11010100`: CSEL and CSINV only (class `condsel`,
   `encodingindex.xml:90598-90738`).

**Branches, Exception Generating and System instructions**, `op1 = 101x`
(`decodeBranchSys`; pp. C4-810, C4-811):

4. **Compare and branch (immediate)**, `[30:25] = 011010`: CBZ and CBNZ, all four
   `(sf, op)` rows (class `compbranch`, `encodingindex.xml:76087-76153`).
5. **Conditional branch (immediate)**, `[31:24] = 01010100`: B.cond only (class
   `condbranch`, `encodingindex.xml:76539-76588`).
6. **Unconditional branch (register)**, `[31:25] = 1101011`: RET only (class `branch_reg`,
   `encodingindex.xml:77621-78017`).
7. **Hints**: the one word `d503201f`, NOP (class `hints`,
   `encodingindex.xml:76787-77016`, row `NOP_HI_hints` at `76851`).

**Data Processing – Immediate**, `op1 = 100x` (`decodeDataProcImm`; p. C4-805):

8. **Move wide (immediate)**, `[28:23] = 100101`: MOVZ only (class `movewide`,
   `encodingindex.xml:75808-75915`).

**Loads and Stores**, `op1 = x1x0` (`decodeLoadStore`; pp. C4-876, C4-878):

9. **Load/store register (immediate)**, `[29:27] = 111`, in its three classes: unsigned
   immediate, `[25:24] = 01` (class `ldst_pos`, `encodingindex.xml:87986-88216`);
   post-indexed, `[25:24] = 00`, `[21] = 0` and `[11:10] = 01` (class `ldst_immpost`,
   `encodingindex.xml:86623-86866`); pre-indexed, the same with `[11:10] = 11` (class
   `ldst_immpre`, `encodingindex.xml:86867-87110`). LDRB only. The three are one item
   here because one instruction page, `ldrb_imm.xml`, covers them.

Each class decoder cuts the word at the box edges of that class's encoding diagram, then
follows the instruction page's Decode section. A `none` from a class decoder is final.

Sources (Arm A64 ISA XML 2026-09, Arm ARM DDI 0487 M.d): the instruction pages
`add_addsub_shift.xml`, `adds_addsub_shift.xml`, `sub_addsub_shift.xml`,
`subs_addsub_shift.xml`, `orr_log_shift.xml`, `b_cond.xml`, `csel.xml`, `csinv.xml`,
`ret.xml`, `cbz.xml`, `cbnz.xml`, `movz.xml`, `nop.xml`, `hint.xml`, `ldrb_imm.xml`; the
class tables in `encodingindex.xml`; `DecodeShift`
(`aarch64/functions/shiftreg/DecodeShift`, `shared_pseudocode.xml:20891-20904`); the A64
encoding index, Arm ARM C4.1 (pp. C4-558, C4-805, C4-808, C4-810, C4-811, C4-813, C4-814,
C4-817, C4-819, C4-821, C4-825, C4-876, C4-878, C4-907, C4-909, C4-925).

## Words that decode to `none`

**Reserved** (UNDEFINED, or UNALLOCATED, which Arm ARM C1.1, p. C1-347, makes UNDEFINED):

* add/subtract `shift = 11` (Decode section: `EndOfDecode(Decode_UNDEF)`);
* add/subtract `sf = 0` and `imm6[5] = 1` (Decode section: `EndOfDecode(Decode_UNDEF)`);
* logical (shifted register) `sf = 0` and `imm6[5] = 1` (Decode section of
  `orr_log_shift.xml:115`, and the same line on the other seven pages of the class:
  `EndOfDecode(Decode_UNDEF)`);
* move wide `sf = 0` and `hw = 1x`, for every `opc` (Decode section of `movz.xml:97`:
  `EndOfDecode(Decode_UNDEF)`; `UNALLOCATED_779_movewide`, `encodingindex.xml:75859`);
* move wide `opc = 01` (`UNALLOCATED_780_movewide` and `UNALLOCATED_781_movewide`,
  `encodingindex.xml:75853`, `75893`);
* conditional select `S = 1` (`UNALLOCATED_918_condsel`, `encodingindex.xml:90665`);
* conditional select `S = 0`, `op2 = 1x` (`UNALLOCATED_919_condsel`,
  `encodingindex.xml:90658`);
* the branch-register rows marked UNALLOCATED, for example `opc = 00x0`, `op2 = 11111`,
  `op3 = 000000`, `op4 ≠ 00000` (`UNALLOCATED_814_branch_reg`, `encodingindex.xml:77689`)
  and `op2 ≠ 11111` (`UNALLOCATED_802_branch_reg`, `:77681`).

**CONSTRAINED UNPREDICTABLE**: LDRB (immediate) with writeback (post-indexed or
pre-indexed) and `Rn = Rt`, `Rn ≠ 31`. The shared Decode section has
(`ldrb_imm.xml:290-292`)

```
if wback && n == t && n != 31 then
    c = ConstrainUnpredictable(Unpredictable_WBOVERLAPLD);
    assert c IN {Constraint_WBSUPPRESS, Constraint_UNKNOWN, Constraint_UNDEF, Constraint_NOP};
```

and Arm ARM K1.2.17.11.1 (p. K1-16824) lists four behaviours, of which one must occur: the
instruction is UNDEFINED, it is a NOP, the load is done with the base register UNKNOWN
afterwards, or it traps to EL2. The XML's own `ConstrainUnpredictable` returns
`Constraint_WBSUPPRESS` for this case (`shared_pseudocode.xml:46549-46550`), which is one
IMPLEMENTATION DEFINED choice. The model picks none: such a word gives `none`.
`Rn = Rt = 31` with writeback is not this case (`n != 31` fails): it is a load into the
zero register with SP written back, and it decodes.

**Not modelled** (allocated, reserved or UNDEFINED in Arm's own tables; this model does
not classify them further): every word outside the modelled classes; add/subtract (extended
register), bit 21 = 1; AND, BIC, ORN, EOR, EON, ANDS and BICS (shifted register), the other
seven instructions of the logical class; BC.cond, `o0 = 1` in the conditional branch class
(FEAT_HBC, which is not in Armv8.0; its Decode section makes the word UNDEFINED where the
feature is not implemented, `bc_cond.xml:71`); CSINC and CSNEG; BR, BLR, the
pointer-authentication returns (`opc = 0010`, `op3 = 00001x`: RETAA, RETAB, RETAASPPCR,
RETABSPPCR) and the rest of the branch-register class; TBZ and TBNZ, which are another
class (test and branch (immediate), `[30:25] = 011011`); MOVN and MOVK, the other two
instructions of the move wide class; every hint word but NOP; in the three load/store
register (immediate) classes every row but LDRB: STRB, LDRSB, LDRH, STRH, LDR, STR and the
SIMD&FP rows (`VR = 1`); LDURB (unscaled immediate, `[11:10] = 00`), LDTRB (unprivileged,
`[11:10] = 10`) and the register-offset loads (`[21] = 1`), which are other classes.

The other hint words are not reserved. `hint.xml:15-16` says: "Some encodings described
here are not allocated in this revision of the architecture, and behave as NOPs." (HINT is
Arm ARM C6.2.172, p. C6-2215.) Others are allocated to instructions of their own, such as
YIELD, BTI or PACIASP. The model decodes the one NOP word only, so for a hint word `none`
means "not modelled", not UNDEFINED.

`none` therefore means "not decoded by this model". It is not a claim that hardware
raises an Undefined Instruction exception (SIGILL) for the word.

## Aliases

Aliases are disassembly names and decode to the instruction they alias: CMP is SUBS with
`Rd = 31`, CMN is ADDS with `Rd = 31` (`subs_addsub_shift.xml:31`,
`adds_addsub_shift.xml:31`); NEG is SUB with `Rn = 31` (`sub_addsub_shift.xml:30`); NEGS is
SUBS with `Rn = 31` and `Rd ≠ 31` (`subs_addsub_shift.xml:35`); CINV and CSETM are CSINV
with conditions on `Rn`, `Rm` and `cond` (`csinv.xml:30`, `:34`); MOV (register) is ORR
(shifted register) with `shift = 00`, `imm6 = 000000` and `Rn = 31`
(`orr_log_shift.xml:31`); MOV (wide immediate) is MOVZ unless `imm16` is zero and `hw` is
not `00` (`movz.xml:20-22`; Arm ARM C6.2.280, p. C6-2444).

## Register 31

The decoder stores the 5-bit register number. Whether 31 means the zero register or the
stack pointer is fixed by the instruction semantics (Arm ARM C1.2.6.1, p. C1-351). Per
class:

* add/subtract (shifted register), logical (shifted register), conditional select,
  unconditional branch (register), compare and branch, move wide: every register is read
  and written through `X{}`, so 31 is the zero register;
* load/store register (immediate): the target `Rt` is written through `X{}`, so for it 31
  is the zero register; the base `Rn` is the stack pointer when it is 31
  (`ldrb_imm.xml:309-314`, `:329-333`);
* conditional branch and NOP have no register field.

## Comparison with Sail

The decode clauses were compared with sail-arm revision
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`, `instrs64.sail`: add/subtract `455-583`, ORR
`2139-2188`, B.cond `2674-2687`, CSEL `10077-10098`, CSINV `10127-10148`, RET `4007-4060`,
CBZ and CBNZ `6586-6622`, MOVZ `38817-38854`, NOP `5423-5428`, LDRB post-indexed
`33144-33226`, pre-indexed `33230-33312` and unsigned immediate `33316-33398`. No
difference was found, but for one case: for an LDRB with writeback and `Rn = Rt ≠ 31` Sail
follows `ConstrainUnpredictable`, and the model gives `none` (see above).

This is a handwritten model. It follows the Arm text; it makes no claim of equivalence
with the ASL or with Sail.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

/-- The data size from the `sf` bit, `datasize = 32 << UInt(sf)` (the Decode sections of
all four add/subtract pages and of `orr_log_shift.xml:120`, `csel.xml:102`,
`csinv.xml:118`, `cbz.xml:86`, `cbnz.xml:86`, `movz.xml:100`): `0` is 32-bit, `1` is
64-bit. -/
def Width.ofSf (sf : BitVec 1) : Width :=
  if sf = 1#1 then .w64 else .w32

/-- Addition or subtraction from the `op` bit of the add/subtract class (class
`addsub_shift`, `encodingindex.xml:90094-90210`): `0` ADD/ADDS, `1` SUB/SUBS. -/
def AddSubOp.ofOp (op : BitVec 1) : AddSubOp :=
  if op = 1#1 then .sub else .add

/-- Arm's `DecodeShift` (`aarch64/functions/shiftreg/DecodeShift`,
`shared_pseudocode.xml:20891-20904`):

```
case op of
    when '00' =>  return ShiftType_LSL;
    when '01' =>  return ShiftType_LSR;
    when '10' =>  return ShiftType_ASR;
    when '11' =>  return ShiftType_ROR;
end;
``` -/
def decodeShift (shift : BitVec 2) : ShiftType :=
  if shift = 0b00#2 then .lsl
  else if shift = 0b01#2 then .lsr
  else if shift = 0b10#2 then .asr
  else .ror

/-- Decode a word of the add/subtract (shifted register) class: ADD, ADDS, SUB, SUBS.

Fields from the diagram (`adds_addsub_shift.xml:48-83`, the same on the other three pages):
`sf[31] op[30] S[29] 01011[28:24] shift[23:22] 0[21] Rm[20:16] imm6[15:10] Rn[9:5] Rd[4:0]`.
The class bits are checked by `decodeDataProcReg`, not here.

Decode section (identical on `add_addsub_shift.xml:99-107`, `adds_addsub_shift.xml:112-120`,
`sub_addsub_shift.xml:111-119`, `subs_addsub_shift.xml:116-124`):

```
if shift == '11' then EndOfDecode(Decode_UNDEF); end;
if sf == '0' && imm6[5] == '1' then EndOfDecode(Decode_UNDEF); end;
let d : integer{} = UInt(Rd);
let n : integer{} = UInt(Rn);
let m : integer{} = UInt(Rm);
let datasize : integer{} = 32 << UInt(sf);
let shift_type : ShiftType = DecodeShift(shift);
let shift_amount : integer = UInt(imm6);
```

Both UNDEFINED cases give `none`. `op` selects ADD or SUB and `S` sets the flags (class
`addsub_shift`, `encodingindex.xml:90094-90210`, rows `ADD_32_addsub_shift` to
`SUBS_64_addsub_shift`). -/
def decodeAddSubShifted (word : BitVec 32) : Option Instr :=
  let sf := word.extractLsb' 31 1
  let op := word.extractLsb' 30 1
  let s := word.extractLsb' 29 1
  let shift := word.extractLsb' 22 2
  let rm := word.extractLsb' 16 5
  let imm6 := word.extractLsb' 10 6
  let rn := word.extractLsb' 5 5
  let rd := word.extractLsb' 0 5
  if shift = 0b11#2 then none
  else if sf = 0#1 ∧ imm6.getLsbD 5 = true then none
  else some (.addSubShifted (Width.ofSf sf) (AddSubOp.ofOp op) (s == 1#1) rd rn rm
    (decodeShift shift) imm6)

/-- Decode a word of the logical (shifted register) class: ORR only.

Fields from the diagram (`orr_log_shift.xml:49-82`; class `log_shift`,
`encodingindex.xml:92164-92198`, Arm ARM p. C4-825):
`sf[31] opc[30:29] 01010[28:24] shift[23:22] N[21] Rm[20:16] imm6[15:10] Rn[9:5] Rd[4:0]`.
The class bits are checked by `decodeDataProcReg`, not here.

Class table (`encodingindex.xml:92218-92329`), by `(opc, N)`: `(00, 0)` AND, `(00, 1)` BIC,
`(01, 0)` ORR, `(01, 1)` ORN, `(10, 0)` EOR, `(10, 1)` EON, `(11, 0)` ANDS, `(11, 1)` BICS,
each at both values of `sf`. Only the ORR rows are decoded (`ORR_32_log_shift`,
`ORR_64_log_shift`, `92232` and `92288`); every other word of the class gives `none` (the
other seven instructions are not modelled). In `Silmaril.Machine.AArch64.Decode.Thms`,
`decode_logicalShifted_not_orr` states this for every word, and `decode_0a010000`,
`decode_0a210000`, `decode_2a2103e0`, `decode_4a010000`, `decode_4a210000`,
`decode_6a010000` and `decode_6a210000` are one word of each of the seven.

Decode section (`orr_log_shift.xml:115-122`):

```
if sf == '0' && imm6[5] == '1' then EndOfDecode(Decode_UNDEF); end;
let d : integer{} = UInt(Rd);
let n : integer{} = UInt(Rn);
let m : integer{} = UInt(Rm);
let datasize : integer{} = 32 << UInt(sf);
let shift_type : ShiftType = DecodeShift(shift);
let shift_amount : integer = UInt(imm6);
```

The UNDEFINED case gives `none`. It is tested first, for every word of the class: the same
line opens the Decode section of all eight pages. Unlike add/subtract, `shift == '11'` is
not UNDEFINED here: it is ROR (`DecodeShift`). -/
def decodeLogicalShifted (word : BitVec 32) : Option Instr :=
  let sf := word.extractLsb' 31 1
  let opc := word.extractLsb' 29 2
  let shift := word.extractLsb' 22 2
  let n := word.extractLsb' 21 1
  let rm := word.extractLsb' 16 5
  let imm6 := word.extractLsb' 10 6
  let rn := word.extractLsb' 5 5
  let rd := word.extractLsb' 0 5
  if sf = 0#1 ∧ imm6.getLsbD 5 = true then none
  else if opc = 0b01#2 ∧ n = 0#1 then
    some (.logicalShifted (Width.ofSf sf) .orr rd rn rm (decodeShift shift) imm6)
  else none

/-- Decode a word of the conditional branch (immediate) class: B.cond only.

Fields from the diagram (`b_cond.xml:31-55`; class `condbranch`,
`encodingindex.xml:76540-76562`, Arm ARM p. C4-811):
`01010100[31:24] imm19[23:5] o0[4] cond[3:0]`.
The class bits are checked by `decodeBranchSys`, not here.

Class table (`encodingindex.xml:76578-76585`): `o0 = 0` is B.cond (`B_only_condbranch`),
`o0 = 1` is BC.cond (`BC_only_condbranch`, FEAT_HBC). Only the B.cond row is decoded;
BC.cond gives `none` (not modelled; FEAT_HBC is not in Armv8.0): `decode_bcCond_none` in
`Silmaril.Machine.AArch64.Decode.Thms`.

Decode section (`b_cond.xml:68-69`), with no UNDEFINED case:

```
let offset : bits(64) = SignExtend{}(imm19::'00');
let condition : bits(4) = cond;
```

The instruction keeps `imm19` as it is in the word. The offset is computed from it when the
instruction is executed (`branchOffset` in `Silmaril.Machine.AArch64.Step.Defs`). -/
def decodeCondBranch (word : BitVec 32) : Option Instr :=
  let imm19 := word.extractLsb' 5 19
  let o0 := word.extractLsb' 4 1
  let cond := word.extractLsb' 0 4
  if o0 = 0#1 then some (.bCond cond imm19) else none

/-- Decode a word of the conditional select class: CSEL and CSINV.

Fields from the class diagram (class `condsel`, `encodingindex.xml:90599-90636`):
`sf[31] op[30] S[29] 11010100[28:21] Rm[20:16] cond[15:12] op2[11:10] Rn[9:5] Rd[4:0]`.
The class bits are checked by `decodeDataProcReg`, not here.

Class table (`encodingindex.xml:90658-90735`): `S = 1` is UNALLOCATED
(`UNALLOCATED_918_condsel`, `90665`), `S = 0` with `op2 = 1x` is UNALLOCATED
(`UNALLOCATED_919_condsel`, `90658`); with `S = 0`, `(op, op2) = (0, 00)` is CSEL,
`(0, 01)` CSINC, `(1, 00)` CSINV, `(1, 01)` CSNEG. Only the CSEL and CSINV rows are
decoded (`CSEL_32_condsel`, `CSEL_64_condsel`, `CSINV_32_condsel`, `CSINV_64_condsel`);
every other word of the class gives `none` (CSINC and CSNEG are not modelled).

Decode section (`csel.xml:99-103`, `csinv.xml:115-119`), with no UNDEFINED case:

```
let d : integer{} = UInt(Rd);
let n : integer{} = UInt(Rn);
let m : integer{} = UInt(Rm);
let datasize : integer{} = 32 << UInt(sf);
let condition : bits(4) = cond;
``` -/
def decodeCondSelect (word : BitVec 32) : Option Instr :=
  let sf := word.extractLsb' 31 1
  let op := word.extractLsb' 30 1
  let s := word.extractLsb' 29 1
  let rm := word.extractLsb' 16 5
  let cond := word.extractLsb' 12 4
  let op2 := word.extractLsb' 10 2
  let rn := word.extractLsb' 5 5
  let rd := word.extractLsb' 0 5
  if s = 0#1 ∧ op = 0#1 ∧ op2 = 0b00#2 then
    some (.condSelect (Width.ofSf sf) .csel rd rn rm cond)
  else if s = 0#1 ∧ op = 1#1 ∧ op2 = 0b00#2 then
    some (.condSelect (Width.ofSf sf) .csinv rd rn rm cond)
  else none

/-- Decode a word of the unconditional branch (register) class: RET only.

Fields from the class diagram (class `branch_reg`, `encodingindex.xml:77622-77649`,
Arm ARM p. C4-817):
`1101011[31:25] opc[24:21] op2[20:16] op3[15:10] Rn[9:5] op4[4:0]`.
The class bits are checked by `decodeBranchSys`, not here.

RET row (`RET_64R_branch_reg`, `encodingindex.xml:77781`; `ret.xml:26-79`):
`opc = 0010`, `op2 = 11111`, `op3 = 000000`, `op4 = 00000`. Decode section (`ret.xml:90`):
`n = UInt(Rn)`.

Every other word of the class gives `none`. BR (`opc = 0000`), BLR, the
pointer-authentication returns (`opc = 0010`, `op3 = 00001x`: RETAA, RETAB, RETAASPPCR,
RETABSPPCR) and the rest are not modelled. Among the UNALLOCATED rows are
`opc = 00x0`, `op2 = 11111`, `op3 = 000000`, `op4 ≠ 00000` (`UNALLOCATED_814_branch_reg`,
`encodingindex.xml:77689`) and `op2 ≠ 11111` (`UNALLOCATED_802_branch_reg`, `77681`). -/
def decodeRet (word : BitVec 32) : Option Instr :=
  let opc := word.extractLsb' 21 4
  let op2 := word.extractLsb' 16 5
  let op3 := word.extractLsb' 10 6
  let rn := word.extractLsb' 5 5
  let op4 := word.extractLsb' 0 5
  if opc = 0b0010#4 ∧ op2 = 0b11111#5 ∧ op3 = 0b000000#6 ∧ op4 = 0b00000#5 then
    some (.ret rn)
  else none

/-- CBZ or CBNZ from the `op` bit of the class compare and branch (immediate) (class
`compbranch`, `encodingindex.xml:76087-76153`): `0` CBZ, `1` CBNZ. -/
def CompareBranchOp.ofOp (op : BitVec 1) : CompareBranchOp :=
  if op = 1#1 then .cbnz else .cbz

/-- Decode a word of the class compare and branch (immediate): CBZ and CBNZ.

Fields from the diagram (`cbz.xml:33-54`, the same on `cbnz.xml`; class `compbranch`,
`encodingindex.xml:76087-76153`, Arm ARM C4.1, p. C4-819):
`sf[31] 011010[30:25] op[24] imm19[23:5] Rt[4:0]`.
The class bits are checked by `decodeBranchSys`, not here.

Class table: `op = 0` is CBZ and `op = 1` is CBNZ, each at both values of `sf`
(`CBZ_32_compbranch`, `CBNZ_32_compbranch`, `CBZ_64_compbranch`, `CBNZ_64_compbranch`).
Every word of the class decodes.

Decode section (`cbz.xml:85-87`, identical on `cbnz.xml:85-87`), with no UNDEFINED case:

```
let t : integer = UInt(Rt);
let datasize : integer{} = 32 << UInt(sf);
let offset : bits(64) = SignExtend{}(imm19::'00');
```

The instruction keeps `imm19` as it is in the word. The offset is computed from it when the
instruction is executed (`branchOffset` in `Silmaril.Machine.AArch64.Step.Defs`). -/
def decodeCompareBranch (word : BitVec 32) : Option Instr :=
  let sf := word.extractLsb' 31 1
  let op := word.extractLsb' 24 1
  let imm19 := word.extractLsb' 5 19
  let rt := word.extractLsb' 0 5
  some (.compareBranch (Width.ofSf sf) (CompareBranchOp.ofOp op) rt imm19)

/-- Decode a word of the class move wide (immediate): MOVZ only.

Fields from the diagram (`movz.xml:39-64`; class `movewide`,
`encodingindex.xml:75808-75915`, Arm ARM C4.1, p. C4-808):
`sf[31] opc[30:29] 100101[28:23] hw[22:21] imm16[20:5] Rd[4:0]`.
The class bits are checked by `decodeDataProcImm`, not here.

Class table: `opc = 00` is MOVN, `10` MOVZ, `11` MOVK; `opc = 01` is UNALLOCATED
(`UNALLOCATED_780_movewide`, `UNALLOCATED_781_movewide`), and `sf = 0` with `hw = 1x` is
UNALLOCATED for every `opc` (`UNALLOCATED_779_movewide`). Only the MOVZ rows are decoded
(`MOVZ_32_movewide`, `MOVZ_64_movewide`); every other word of the class gives `none` (MOVN
and MOVK are not modelled).

Decode section (`movz.xml:97-102`):

```
if sf == '0' && hw[1] == '1' then EndOfDecode(Decode_UNDEF); end;
let d : integer = UInt(Rd);
let datasize : integer{} = 32 << UInt(sf);
let imm : bits(16) = imm16;
let pos : integer{} = UInt(hw) << 4;
```

The UNDEFINED case gives `none`. It is tested first, for every word of the class: the same
line opens the Decode sections of MOVN and MOVK. The instruction keeps `hw` as it is in the
word; `pos` is computed from it when the instruction is executed (`moveWideValue` in
`Silmaril.Machine.AArch64.Step.Defs`). -/
def decodeMoveWide (word : BitVec 32) : Option Instr :=
  let sf := word.extractLsb' 31 1
  let opc := word.extractLsb' 29 2
  let hw := word.extractLsb' 21 2
  let imm16 := word.extractLsb' 5 16
  let rd := word.extractLsb' 0 5
  if sf = 0#1 ∧ hw.getLsbD 1 = true then none
  else if opc = 0b10#2 then some (.moveWide (Width.ofSf sf) .movz rd imm16 hw)
  else none

/-- Decode a word of the class load/store register (unsigned immediate): LDRB only.

Fields from the diagram (`ldrb_imm.xml:193-227`; class `ldst_pos`,
`encodingindex.xml:87986-88216`, Arm ARM C4.1, p. C4-925):
`size[31:30] 111[29:27] VR[26] 01[25:24] opc[23:22] imm12[21:10] Rn[9:5] Rt[4:0]`.
The class bits are checked by `decodeLoadStore`, not here.

Only the LDRB row is decoded (`LDRB_32_ldst_pos`: `size = 00`, `VR = 0`, `opc = 01`); every
other word of the class gives `none` (STRB, LDRSB, LDRH, STRH, LDR, STR, the SIMD&FP rows
and the rest are not modelled).

Decode section (`ldrb_imm.xml:241-243`):

```
var wback : boolean = FALSE;
let postindex : boolean = FALSE;
let offset : bits(64) = LSL(ZeroExtend{64}(imm12), 0);
```

There is no writeback, so the CONSTRAINED UNPREDICTABLE case of the shared Decode section
(`ldrb_imm.xml:290`: `wback && n == t && n != 31`) cannot occur: `LDRB W1, [X1]` is defined
and decodes. The instruction keeps `imm12` as it is in the word, in
`IndexMode.unsignedOffset`. -/
def decodeLoadStoreUnsigned (word : BitVec 32) : Option Instr :=
  let size := word.extractLsb' 30 2
  let vr := word.extractLsb' 26 1
  let opc := word.extractLsb' 22 2
  let imm12 := word.extractLsb' 10 12
  let rn := word.extractLsb' 5 5
  let rt := word.extractLsb' 0 5
  if size = 0b00#2 ∧ vr = 0#1 ∧ opc = 0b01#2 then
    some (.loadStoreImm .ldrb rt rn (.unsignedOffset imm12))
  else none

/-- Decode a word of the class load/store register (immediate post-indexed): LDRB only.

Fields from the diagram (`ldrb_imm.xml:53-94`; class `ldst_immpost`,
`encodingindex.xml:86623-86866`, Arm ARM C4.1, p. C4-907):
`size[31:30] 111[29:27] VR[26] 00[25:24] opc[23:22] 0[21] imm9[20:12] 01[11:10] Rn[9:5]
Rt[4:0]`.
The class bits are checked by `decodeLoadStore`, not here.

Only the LDRB row is decoded (`LDRB_32_ldst_immpost`, `encodingindex.xml:86686`:
`size = 00`, `VR = 0`, `opc = 01`); every other word of the class gives `none`.

Decode section (`ldrb_imm.xml:108-110`):

```
var wback : boolean = TRUE;
let postindex : boolean = TRUE;
let offset : bits(64) = SignExtend{}(imm9);
```

and then the shared Decode section (`ldrb_imm.xml:283-299`), of which the part that matters
is

```
let t : integer{} = UInt(Rt);
let n : integer{} = UInt(Rn);
if wback && n == t && n != 31 then
    c = ConstrainUnpredictable(Unpredictable_WBOVERLAPLD);
    assert c IN {Constraint_WBSUPPRESS, Constraint_UNKNOWN, Constraint_UNDEF, Constraint_NOP};
```

With `Rn = Rt` and `Rn ≠ 31` the load is CONSTRAINED UNPREDICTABLE (Arm ARM K1.2.17.11.1,
p. K1-16824), and the model gives `none` (module documentation). With `Rn = Rt = 31` it is
defined: a load into the zero register with SP written back. The instruction keeps `imm9`
as it is in the word, in `IndexMode.postIndex`. -/
def decodeLoadStorePost (word : BitVec 32) : Option Instr :=
  let size := word.extractLsb' 30 2
  let vr := word.extractLsb' 26 1
  let opc := word.extractLsb' 22 2
  let imm9 := word.extractLsb' 12 9
  let rn := word.extractLsb' 5 5
  let rt := word.extractLsb' 0 5
  if size = 0b00#2 ∧ vr = 0#1 ∧ opc = 0b01#2 then
    if rn = rt ∧ rn ≠ 31#5 then none
    else some (.loadStoreImm .ldrb rt rn (.postIndex imm9))
  else none

/-- Decode a word of the class load/store register (immediate pre-indexed): LDRB only.

Fields from the diagram (`ldrb_imm.xml:123-164`; class `ldst_immpre`,
`encodingindex.xml:86867-87110`, Arm ARM C4.1, p. C4-909): those of the post-indexed class
with `11` in bits 11:10,
`size[31:30] 111[29:27] VR[26] 00[25:24] opc[23:22] 0[21] imm9[20:12] 11[11:10] Rn[9:5]
Rt[4:0]`.
The class bits are checked by `decodeLoadStore`, not here.

Only the LDRB row is decoded (`LDRB_32_ldst_immpre`: `size = 00`, `VR = 0`, `opc = 01`);
every other word of the class gives `none`.

Decode section (`ldrb_imm.xml:178-180`):

```
var wback : boolean = TRUE;
let postindex : boolean = FALSE;
let offset : bits(64) = SignExtend{}(imm9);
```

and then the shared Decode section, as for `decodeLoadStorePost`: with `Rn = Rt` and
`Rn ≠ 31` the load is CONSTRAINED UNPREDICTABLE and the model gives `none`. The instruction
keeps `imm9` as it is in the word, in `IndexMode.preIndex`. -/
def decodeLoadStorePre (word : BitVec 32) : Option Instr :=
  let size := word.extractLsb' 30 2
  let vr := word.extractLsb' 26 1
  let opc := word.extractLsb' 22 2
  let imm9 := word.extractLsb' 12 9
  let rn := word.extractLsb' 5 5
  let rt := word.extractLsb' 0 5
  if size = 0b00#2 ∧ vr = 0#1 ∧ opc = 0b01#2 then
    if rn = rt ∧ rn ≠ 31#5 then none
    else some (.loadStoreImm .ldrb rt rn (.preIndex imm9))
  else none

/-- Decode a word of the group Data Processing – Register, top-level `op1 [28:25] = x101`
(Arm ARM C4.1, pp. C4-558, C4-821). The group bits are checked by `decode`, not here. The
class is chosen by these tests, in this order:

* `[28:24] = 01011`, `[21] = 0`: add/subtract (shifted register), `decodeAddSubShifted`. In
  the group table `op1 [28] = 0`, `op2 [24:21] = 1xx0` (p. C4-821).
* `[28:24] = 01010`: logical (shifted register), `decodeLogicalShifted`. In the group table
  `op1 [28] = 0`, `op2 [24:21] = 0xxx` (p. C4-821); class diagram p. C4-825.
* `[28:21] = 11010100`: conditional select, `decodeCondSelect`. In the group table
  `op1 [28] = 1`, `op2 [24:21] = 0100` (p. C4-821).

Every other word of the group gives `none`. The three patterns differ in bits 28:24
(`01011`, `01010`, `11010`), so at most one test holds. -/
def decodeDataProcReg (word : BitVec 32) : Option Instr :=
  if word.extractLsb' 24 5 = 0b01011#5 ∧ word.extractLsb' 21 1 = 0#1 then
    decodeAddSubShifted word
  else if word.extractLsb' 24 5 = 0b01010#5 then
    decodeLogicalShifted word
  else if word.extractLsb' 21 8 = 0b11010100#8 then
    decodeCondSelect word
  else none

/-- Decode a word of the group Branches, Exception Generating and System instructions,
top-level `op1 [28:25] = 101x` (Arm ARM C4.1, pp. C4-558, C4-810, C4-811). The group bits
are checked by `decode`, not here. The class is chosen by these tests, in this order:

* `[30:25] = 011010`: compare and branch (immediate), `decodeCompareBranch`. In the group
  table `op0 [31:29] = x01` with `op1 [25:12] = 0x…x` (p. C4-811); class diagram p. C4-819.
* `[28:24] = 10100`, `[31:29] = 010`: conditional branch (immediate), `decodeCondBranch`.
  In the group table `op0 [31:29] = 010` with `op1 [25:12] = 00x…x` (p. C4-810); class
  diagram p. C4-811, whose two fixed boxes are `010[31:29]` and `10100[28:24]`
  (`encodingindex.xml:76541-76552`).
* `[31:25] = 1101011`: unconditional branch (register), `decodeRet`. In the group table
  `op0 [31:29] = 110` with `op1 [25:12] = 1x…x` (p. C4-810); class diagram p. C4-817.
* the word is `d503201f`: NOP, the row `NOP_HI_hints` of the class hints
  (`encodingindex.xml:76851`; `nop.xml:32-77`; pp. C4-813, C4-814). Its Decode section is
  `// Empty.` (`nop.xml:88`), so there is no class decoder: the result is `some .nop`.

Every other word of the group gives `none`. That includes every other hint word:
`hint.xml:15-16` says that the unallocated ones "behave as NOPs", and the model does not
decode them (module documentation).

The four tests exclude each other. Bits 31:29 are `x01` for compare and branch, `010` for
B.cond, and `110` for RET and for NOP; RET has `1011` in bits 28:25 and NOP has `1010`. The
test for the conditional branch class needs both boxes: a CBZ has `10100` in bits 28:24 as
well, with `x01` in bits 31:29. -/
def decodeBranchSys (word : BitVec 32) : Option Instr :=
  if word.extractLsb' 25 6 = 0b011010#6 then
    decodeCompareBranch word
  else if word.extractLsb' 24 5 = 0b10100#5 ∧ word.extractLsb' 29 3 = 0b010#3 then
    decodeCondBranch word
  else if word.extractLsb' 25 7 = 0b1101011#7 then
    decodeRet word
  else if word = 0xd503201f#32 then
    some .nop
  else none

/-- Decode a word of the group Data Processing – Immediate, top-level `op1 [28:25] = 100x`
(Arm ARM C4.1, pp. C4-558, C4-805). The group bits are checked by `decode`, not here. One
class is decoded:

* `[28:23] = 100101`: move wide (immediate), `decodeMoveWide`. In the group table
  `op1 [25:22] = 101x` (p. C4-805); class diagram p. C4-808.

Every other word of the group gives `none` (not modelled: PC-relative addressing,
add/subtract (immediate), logical (immediate), bitfield, extract and the rest). -/
def decodeDataProcImm (word : BitVec 32) : Option Instr :=
  if word.extractLsb' 23 6 = 0b100101#6 then decodeMoveWide word else none

/-- Decode a word of the group Loads and Stores, top-level `op1 [28:25] = x1x0` (Arm ARM
C4.1, pp. C4-558, C4-876, C4-878). The group bits are checked by `decode`, not here. The
class is chosen by these tests, in this order:

* `[29:27] = 111`, `[25:24] = 01`: load/store register (unsigned immediate),
  `decodeLoadStoreUnsigned`; class diagram p. C4-925.
* `[29:27] = 111`, `[25:24] = 00`, `[21] = 0`, `[11:10] = 01`: load/store register
  (immediate post-indexed), `decodeLoadStorePost`; class diagram p. C4-907.
* `[29:27] = 111`, `[25:24] = 00`, `[21] = 0`, `[11:10] = 11`: load/store register
  (immediate pre-indexed), `decodeLoadStorePre`; class diagram p. C4-909.

Every other word of the group gives `none`. In the group table (p. C4-878) these classes
have `op0 [31:28] = xx11`; with `[24] = 0` and `[21] = 0`, bits 11:10 choose among four
classes: `00` unscaled immediate (LDURB), `01` post-indexed, `10` unprivileged (LDTRB),
`11` pre-indexed; with `[21] = 1` the class is another one (register offset among them).
The three tests exclude each other: they differ in bits 25:24 or in bits 11:10. -/
def decodeLoadStore (word : BitVec 32) : Option Instr :=
  if word.extractLsb' 27 3 = 0b111#3 ∧ word.extractLsb' 24 2 = 0b01#2 then
    decodeLoadStoreUnsigned word
  else if word.extractLsb' 27 3 = 0b111#3 ∧ word.extractLsb' 24 2 = 0b00#2 ∧
      word.extractLsb' 21 1 = 0#1 ∧ word.extractLsb' 10 2 = 0b01#2 then
    decodeLoadStorePost word
  else if word.extractLsb' 27 3 = 0b111#3 ∧ word.extractLsb' 24 2 = 0b00#2 ∧
      word.extractLsb' 21 1 = 0#1 ∧ word.extractLsb' 10 2 = 0b11#2 then
    decodeLoadStorePre word
  else none

/-- Decode a 32-bit A64 word of the modelled slice; `none` for every other word (reserved,
CONSTRAINED UNPREDICTABLE or not modelled, see the module docstring).

Two levels, as in the A64 encoding index (Arm ARM C4.1). First the group, from the
top-level field `op1 [28:25]` (p. C4-558), by these tests in this order:

1. `[27:25] = 101`, that is `op1 = x101`: Data Processing – Register (p. C4-821),
   `decodeDataProcReg`.
2. `[28:26] = 101`, that is `op1 = 101x`: Branches, Exception Generating and System
   instructions (pp. C4-810, C4-811), `decodeBranchSys`.
3. `[28:26] = 100`, that is `op1 = 100x`: Data Processing – Immediate (p. C4-805),
   `decodeDataProcImm`.
4. `[27] = 1` and `[25] = 0`, that is `op1 = x1x0`: Loads and Stores (pp. C4-876, C4-878),
   `decodeLoadStore`.

Every other word gives `none`. Then the class inside the group, by the tests of the
dispatcher in their order; a `none` from a dispatcher or a class decoder is final:

* `decodeDataProcReg`: `[28:24] = 01011` and `[21] = 0`, `decodeAddSubShifted`;
  `[28:24] = 01010`, `decodeLogicalShifted`; `[28:21] = 11010100`, `decodeCondSelect`.
* `decodeBranchSys`: `[30:25] = 011010` (p. C4-819), `decodeCompareBranch`;
  `[28:24] = 10100` and `[31:29] = 010`, `decodeCondBranch`; `[31:25] = 1101011`,
  `decodeRet`; the word `d503201f` (pp. C4-813, C4-814), `some .nop`.
* `decodeDataProcImm`: `[28:23] = 100101` (p. C4-808), `decodeMoveWide`.
* `decodeLoadStore`: `[29:27] = 111` and `[25:24] = 01` (p. C4-925),
  `decodeLoadStoreUnsigned`; `[29:27] = 111`, `[25:24] = 00`, `[21] = 0` and
  `[11:10] = 01` (p. C4-907), `decodeLoadStorePost`; the same with `[11:10] = 11`
  (p. C4-909), `decodeLoadStorePre`.

**The result does not depend on the order of the tests.** The four group tests exclude
each other: bits 28:25 are `x101`, `101x`, `100x` and `x1x0`, and no value fits two of
these patterns (the first has bit 25 set and the fourth has it clear; the second and third
have bit 27 clear, the first and fourth have it set; the second and third differ in bit
26). Inside each group the class tests exclude each other as well (`decodeDataProcReg`,
`decodeBranchSys`, `decodeLoadStore`).

**A class test of the first two groups implies its group test.** `01011` and `01010` in
bits 28:24 and `11010100` in bits 28:21 have `101` in bits 27:25; `011010` in bits 30:25,
`10100` in bits 28:24, `1101011` in bits 31:25 and the word `d503201f` have `101` in bits
28:26. So a word that passes one of these seven class tests reaches the same class decoder
as it would with one flat list of the class tests, in any order. The diagram-form theorems
of `Silmaril.Machine.AArch64.Decode.Thms` state the result for every word of each class. -/
def decode (word : BitVec 32) : Option Instr :=
  if word.extractLsb' 25 3 = 0b101#3 then decodeDataProcReg word
  else if word.extractLsb' 26 3 = 0b101#3 then decodeBranchSys word
  else if word.extractLsb' 26 3 = 0b100#3 then decodeDataProcImm word
  else if word.extractLsb' 27 1 = 1#1 ∧ word.extractLsb' 25 1 = 0#1 then decodeLoadStore word
  else none

end Silmaril.Machine.AArch64
