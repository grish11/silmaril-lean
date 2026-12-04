module

public import Silmaril.Machine.AArch64.Fixtures.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms
public import Silmaril.Machine.AArch64.State.Thms
import Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32
import Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32

/-!
# AArch64 fixtures `sat_add_u32` and `clamp_i32`: from entry to RET, for all inputs

Statements about `Silmaril.Machine.AArch64.Fixtures.Defs`. There are two fixtures, and each
has its own part below: `sat_add_u32`, a straight line of three instructions, and
`clamp_i32`, seven instructions with a conditional branch and two ways to a RET.

## The fixture `sat_add_u32`

The fixture is the three words
`ADDS W0, W0, W1`; `CSINV W0, W0, WZR, CC`; `RET` that the pinned listing
(`tools/aarch64-difftest/fixtures/pinned/words.txt`) has for the function
`sat_add_u32` of `examples/elf-ladder/01-leaf-arith/arith.c:34-37`, here put on one line:

```
u32 sat_add_u32(u32 a, u32 b) { u32 s = a + b; return s < a ? 0xffffffffu : s; }
```

### What "entry to RET" means here

`satAddU32.Returns base 3 start final` (`Fixture.Returns`): `start` is at the first word
and its memory holds the three words; exactly three instructions retire and give `final`;
before each of the three the PC is an address of the fixture's code; the PC of `final` is
the value X30 had in `start`; and that value is not an address of the code. So the run
leaves the code for the first time after the third instruction, and it leaves it to the
return address. The third word is a RET (`satAddU32_decodes`).

### The statements

* **The fixture.** `satAddU32_decodes`: the three words decode to ADDS, CSINV and RET, and
  none of them fails to decode. `SatAddU32.memory_wellFormed`: the memory of the examples is
  well-formed, so no fetch in it fails for a missing byte. `SatAddU32.fetch_0`,
  `SatAddU32.fetch_4`, `SatAddU32.fetch_8`: the three words are fetched at `0x1000`,
  `0x1004` and `0x1008`.
* **Runs.** `MState.run_succ_of_step`: a retired step is one step of a run.
  `SatAddU32.run_of_exec`: a run of three steps from the entry is the three decoded
  instructions executed in sequence, whatever the registers hold.
* **All inputs.** `SatAddU32.returns`: from every register state whose PC is the entry and
  whose X30 is not an address of the code, the fixture returns after three instructions in
  `SatAddU32.final`. `SatAddU32.run_eq`: the run alone, without the condition on X30.
* **What the final state is.** `SatAddU32.final_x0`: all 64 bits of X0 are the C result
  zero-extended. `SatAddU32.final_other`, `SatAddU32.final_sp`: every other register and SP
  are unchanged. `SatAddU32.final_pc`: the PC is the entry X30. `SatAddU32.final_nzcv`: the
  flags are those of Arm's arithmetic `AddWithCarry` on the entry W0 and W1.
* **The entry of the examples.** `SatAddU32.entry_returns`: `returns` at
  `SatAddU32.entry x0 x1`, for all 64-bit `x0` and `x1`.
* **The C function as numbers.** `satAddU32Spec_toNat`: as natural numbers the C result is
  `min (a + b) (2^32 - 1)`, the sum capped at the largest 32-bit number.
* **After the return.** `SatAddU32.step_after_return`: in the memory of the examples no
  further instruction retires after the return: the return address `0x4000` is not
  mapped, and a step there is a fetch fault. This is a fact about the memory of the
  examples, not about the function.
* **Seven rows.** `SatAddU32.run_small`, `run_zero_argument`, `run_signed_overflow`,
  `run_max_not_saturated`, `run_saturated_zero`, `run_saturated_nonzero`,
  `run_saturated_both_top`: seven runs on literals, with all of X0, the four flags and the
  PC at return written out. Beside each, `SatAddU32.spec_small` and so on: the C result for
  the same 32-bit arguments.

### The seven rows

The rows are evidence worked out by hand. Each is proved by `SatAddU32.run_of_exec` and
then by evaluating `Instr.exec` of the three instructions on the literals. They do not use
`SatAddU32.run_eq`, `SatAddU32.final` or `satAddU32Spec`, so they do not rest on the
argument of the all-inputs theorem. The expected X0 is a 64-bit literal.

| row | W0 | W1 | sum | N Z C V | W0 at return |
|---|---|---|---|---|---|
| `run_small` | `2` | `3` | `5` | 0 0 0 0 | `5` |
| `run_zero_argument` | `5` | `0` | `5` | 0 0 0 0 | `5` |
| `run_signed_overflow` | `0x7FFFFFFF` | `1` | `0x80000000` | 1 0 0 1 | `0x80000000` |
| `run_max_not_saturated` | `0xFFFFFFFE` | `1` | `0xFFFFFFFF` | 1 0 0 0 | `0xFFFFFFFF` |
| `run_saturated_zero` | `0xFFFFFFFF` | `1` | `0` | 0 1 1 0 | `0xFFFFFFFF` |
| `run_saturated_nonzero` | `0xFFFFFFFF` | `2` | `1` | 0 0 1 0 | `0xFFFFFFFF` |
| `run_saturated_both_top` | `0x80000000` | `0x80000000` | `0` | 0 1 1 1 | `0xFFFFFFFF` |

Why these seven:

1. `run_small`: no flag is set and the sum is returned.
2. `run_zero_argument`: the second argument is 0, so the sum is `a` itself and nothing
   wrapped. A C source misread as `s <= a` would saturate here, and on no other row.
3. `run_signed_overflow`: signed overflow is not unsigned overflow. V is 1 and C is 0, and
   the sum `0x80000000` is returned, not `0xFFFFFFFF`. A select on V would fail here.
4. `run_max_not_saturated`: the result is `0xFFFFFFFF` and it is the sum; nothing
   saturated. X0 at return is the same as in the next three rows. C, which is 0 here and 1
   there, is the flag that says the result is the sum and not the saturation value.
5. `run_saturated_zero`: the sum wraps to 0 and the result is `0xFFFFFFFF`. X0 enters as
   `0xDEADBEEF_FFFFFFFF`.
6. `run_saturated_nonzero`: the sum wraps to 1, so Z is 0. A CSINV on NE in place of CC
   would keep the sum here and would fail; it would pass row 5. X1 enters as
   `0x01234567_00000002`.
7. `run_saturated_both_top`: both arguments have bit 31 set; C and V are both 1.

Rows 5 and 6 enter with bits 63:32 of X0 or X1 not zero. The junk does not reach the
result: a 32-bit read ignores those bits and a 32-bit write clears them (Arm ARM
DDI 0487 M.d, C1.2.6.1, p. C1-351), and X0 at return is `0x00000000_FFFFFFFF`. For all
inputs this is `SatAddU32.final_x0`: X0 at return depends on W0 and W1 at entry only.

### Limits, and what is not claimed

* **The code address is fixed.** `SatAddU32.base` is `0x1000` in every theorem here. None
  of the three instructions has the PC as an operand, but nothing is stated for another
  address.
* **The hypothesis `outside` is needed.** `SatAddU32.returns` assumes that X30 at entry is
  not an address of the code. If X30 pointed into the code, the PC after the RET would be
  inside it, and the field `outside` of `Fixture.Returns` would be false.
  `SatAddU32.run_eq` has no such hypothesis.
* **The return address may be anything else.** It need not be mapped or aligned: the RET
  retires, and what a step at the return address does is not part of these statements.
* **The condition CC.** The all-inputs proof reads CC as "C is 0" (Arm ARM C1.2.4,
  Table C1-1, p. C1-350: `0011`, CC or LO, "Carry clear", `C == 0`).
* `satAddU32Spec` is the C source transcribed by hand; no C semantics is modelled, and no
  claim is made about the compiler or about the procedure call standard beyond the places
  of the two arguments, of the result and of the return address (`SatAddU32.entry`).
* The rows compare X0, the flags and the PC. The other registers, SP and the memory are
  covered by `SatAddU32.returns`, `SatAddU32.final_other` and `SatAddU32.final_sp` only.

Proofs longer than a few lines: module `Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32`.

## The fixture `clamp_i32`

The fixture is the seven words that the pinned listing has for the function `clamp_i32` of
`examples/elf-ladder/01-leaf-arith/arith.c:17-21`:

```
int clamp_i32(int x, int lo, int hi) {
  if (x < lo) return lo;
  if (x > hi) return hi;
  return x;
}
```

With the code at `0x1000`:

| address | instruction | what it does here |
|---|---|---|
| `0x1000` | `CMP W0, W1` | flags of `x - lo` |
| `0x1004` | `B.LT` to `0x1014` | taken when `x < lo`, signed |
| `0x1008` | `CMP W0, W2` | flags of `x - hi` |
| `0x100C` | `CSEL W0, W0, W2, LE` | W0 stays `x` when `x ≤ hi`, signed; else W0 = `hi` |
| `0x1010` | `RET` | |
| `0x1014` | `MOV W0, W1` | W0 = `lo` |
| `0x1018` | `RET` | |

### What "entry to RET" means here

There are two ways from the entry to a RET, and `ClampI32.below s` says which one a run
from the register state `s` takes. It is the first comparison of the C source, `x < lo`,
on W0 and W1 of `s` read as signed numbers.

* `x < lo`: the B.LT is taken. Four instructions run, at `0x1000`, `0x1004`, `0x1014` and
  `0x1018`.
* otherwise: the B.LT is not taken. Five instructions run, at `0x1000`, `0x1004`, `0x1008`,
  `0x100C` and `0x1010`.

`ClampI32.steps s` is that number, 4 or 5. `clampI32.Returns base (steps s) start final`
(`Fixture.Returns`) then says: `start` is at the first word and its memory holds the seven
words; exactly `steps s` instructions retire and give `final`; before each of them the PC
is an address of the fixture's code; the PC of `final` is the value X30 had in `start`; and
that value is not an address of the code.

### The statements

* **The fixture.** `clampI32_decodes`: the seven words decode to CMP, B.LT, CMP, CSEL, RET,
  MOV and RET, and none of them fails to decode. `ClampI32.memory_wellFormed`: the memory
  of the examples is well-formed. `ClampI32.fetch_0`, `fetch_4`, `fetch_8`, `fetch_c`,
  `fetch_10`, `fetch_14`, `fetch_18`: the seven words are fetched at `0x1000` to `0x1018`.
* **Runs.** `ClampI32.run_taken_of_exec`: when the condition LT holds on the flags after the
  first CMP, a run of four steps from the entry is CMP, B.LT, MOV and RET executed in
  sequence. `ClampI32.run_notTaken_of_exec`: when it does not hold, a run of five steps is
  CMP, B.LT, CMP, CSEL and RET executed in sequence.
* **All inputs.** `ClampI32.returns`: from every register state whose PC is the entry and
  whose X30 is not an address of the code, the fixture returns after `ClampI32.steps`
  instructions in `ClampI32.final`. `ClampI32.run_eq`: the run alone, without the condition
  on X30.
* **What the final state is.** `ClampI32.final_x0`: all 64 bits of X0 are the C result
  zero-extended. `ClampI32.final_other`, `ClampI32.final_sp`: every other register and SP
  are unchanged. `ClampI32.final_pc`: the PC is the entry X30. `ClampI32.final_nzcv`: the
  flags are those of Arm's arithmetic `AddWithCarry` for the last CMP that ran: `CMP W0, W1`
  when `x < lo`, and `CMP W0, W2` when not.
* **The entry of the examples.** `ClampI32.entry_returns`: `returns` at
  `ClampI32.entry x0 x1 x2`, for all 64-bit `x0`, `x1` and `x2`.
* **The C function on integers.** `clampI32Spec_toInt`: the C text with the three arguments
  and the result read as signed integers.
* **After the return.** `ClampI32.step_after_return`: in the memory of the examples no
  further instruction retires after the return. This is a fact about the memory of the
  examples, not about the function.
* **Eleven rows.** `ClampI32.run_below`, `run_above`, `run_in_range`, `run_at_lo`,
  `run_at_hi`, `run_negative_lo`, `run_min_overflow`, `run_max_overflow`, `run_crossed`,
  `run_negative_in_range`, `run_crossed_at_lo`: eleven runs on literals, with all of X0,
  the four flags and the PC at return written out. Beside each, `ClampI32.spec_below` and
  so on: the C result for the same 32-bit arguments.

### The eleven rows

The rows are evidence worked out by hand. Each is proved by `ClampI32.run_taken_of_exec` or
`ClampI32.run_notTaken_of_exec` and then by evaluating `Instr.exec` of the four or five
instructions on the literals. They do not use `ClampI32.run_eq`, `ClampI32.final`,
`ClampI32.steps` or `clampI32Spec`, so they do not rest on the argument of the all-inputs
theorem. The expected X0 is a 64-bit literal, and the number of steps is written as 4 or 5.

The flags at return are those of the last CMP that ran: `x - lo` in a row of four steps,
`x - hi` in a row of five. They are the flags of `AddWithCarry(x, NOT y, '1')`
(`subs_addsub_shift.xml:231-240`, `shared_pseudocode.xml:41060-41070`). In the table, W0,
W1 and W2 are the low halves of X0, X1 and X2 at entry, as signed numbers.

| row | W0 = `x` | W1 = `lo` | W2 = `hi` | steps | N Z C V | W0 at return |
|---|---|---|---|---|---|---|
| `run_below` | `-5` | `0` | `10` | 4 | 1 0 1 0 | `0` |
| `run_above` | `20` | `0` | `10` | 5 | 0 0 1 0 | `10` |
| `run_in_range` | `7` | `0` | `10` | 5 | 1 0 0 0 | `7` |
| `run_at_lo` | `0` | `0` | `10` | 5 | 1 0 0 0 | `0` |
| `run_at_hi` | `10` | `0` | `10` | 5 | 0 1 1 0 | `10` |
| `run_negative_lo` | `5` | `-10` | `10` | 5 | 1 0 0 0 | `5` |
| `run_min_overflow` | `-2^31` | `1` | `10` | 4 | 0 0 1 1 | `1` |
| `run_max_overflow` | `2^31 - 1` | `-1` | `10` | 5 | 0 0 1 0 | `10` |
| `run_crossed` | `5` | `10` | `0` | 4 | 1 0 0 0 | `10` |
| `run_negative_in_range` | `-5` | `-10` | `10` | 5 | 1 0 1 0 | `-5` |
| `run_crossed_at_lo` | `10` | `10` | `0` | 5 | 0 0 1 0 | `0` |

Why these eleven:

1. `run_below`: `x < lo`, the way of four instructions. `x` is `0xFFFFFFFB`; an unsigned
   comparison would find it above `hi` and give 10. X0 enters as `0xDEADBEEF_FFFFFFFB` and
   X1 as `0x01234567_00000000`.
2. `run_above`: `x > hi`; the CSEL writes `hi`. X2 enters as `0xCAFEF00D_0000000A`.
3. `run_in_range`: `lo ≤ x ≤ hi`; the CSEL keeps `x`. X0 enters as `0x12345678_00000007`.
4. `run_at_lo`: `x = lo`. The first CMP gives Z = 1 and N = V, so LT does not hold and five
   instructions run. A B.LE in place of the B.LT would take the branch: X0 would be the
   same, and the number of steps (4) and the flags at return (0 1 1 0) would not.
5. `run_at_hi`: `x = hi`, for the record. The second CMP gives Z = 1, LE holds, and the
   CSEL keeps `x`. A CSEL on LT would write `hi`, the same number, so this row does not
   tell LE from LT. `Rel.Examples.ble_taken_accepts_z` and
   `Rel.Examples.blt_not_taken_accepts_z` of `Silmaril.Machine.AArch64.Rel.Examples.Thms`
   do, for B.cond, on flags with Z = 1.
6. `run_negative_lo`: `lo` is `0xFFFFFFF6`. An unsigned comparison would find `x < lo` and
   give `lo`.
7. `run_min_overflow`: `x - lo` is `-2^31 - 1`, which overflows: the result `0x7FFFFFFF` is
   positive (N = 0) and V = 1. LT is N ≠ V, so the branch is taken. A test of N alone
   would not take it.
8. `run_max_overflow`: the overflow the other way. `x - lo` is `2^31`: N = 1 and V = 1
   after the first CMP, so LT does not hold. A test of N alone would take the branch and
   give `-1`.
9. `run_crossed`: `lo > hi`. The C text tests `x < lo` first and returns `lo`. X1 enters
   as `0xAAAAAAAA_0000000A`.
10. `run_negative_in_range`: `x` and `lo` are negative and `x` is in range, so the result is
    `x` = `0xFFFFFFFB`. An unsigned second comparison would find `0xFFFFFFFB` above `hi` and
    give 10. The result has bit 31 set, and X0 at return is `0x00000000_FFFFFFFB`: a write
    that extended with the sign bit would give `0xFFFFFFFF_FFFFFFFB`. That is also what X0
    enters as, so a CSEL that wrote nothing would give it too.
11. `run_crossed_at_lo`: `lo > hi` and `x = lo`. `x < lo` does not hold, so five
    instructions run; `hi < x` holds, and the result is `hi` = 0. A first test `x <= lo`
    in place of `x < lo` would return `lo` = 10. X2 enters as `0xBBBBBBBB_00000000`.

Rows 1, 2, 3, 9, 10 and 11 enter with bits 63:32 of X0, X1 or X2 not zero. The junk does not reach
the result: a 32-bit read ignores those bits and a 32-bit write clears them (Arm ARM
DDI 0487 M.d, C1.2.6.1, p. C1-351). For all inputs this is `ClampI32.final_x0`.

### Limits, and what is not claimed

* **The code address is fixed.** `ClampI32.base` is `0x1000` in every theorem here. The
  B.LT names its target by an offset from its own address, but nothing is stated for
  another address.
* **The memory is fixed.** `ClampI32.memory` holds the seven words and nothing else. No
  instruction of the fixture reads or writes memory, but nothing is stated for a memory
  with other regions.
* **The hypothesis `outside` is needed.** `ClampI32.returns` assumes that X30 at entry is
  not an address of the code, as `SatAddU32.returns` does. `ClampI32.run_eq` has no such
  hypothesis.
* **The return address may be anything else.** It need not be mapped or aligned.
* **The number of steps and the flags depend on the input.** `ClampI32.steps` and the flags
  of `ClampI32.final` are functions of W0 and W1 at entry. The theorems say what they are;
  they do not say that a caller may use the flags.
* **The conditions LT and LE.** The all-inputs proof reads LT as `x < y` and LE as `x ≤ y`
  on signed numbers after `CMP x, y` (`condHolds_lt_subs`, `condHolds_le_subs` of
  `Silmaril.Machine.AArch64.Flags.Thms`; Arm ARM C1.2.4, Table C1-1, p. C1-350: `1011`, LT,
  "Signed less than", `N != V`; `1101`, LE, "Signed less than or equal",
  `!(Z == 0 && N == V)`).
* `clampI32Spec` is the C source transcribed by hand, and `clampI32Spec_toInt` is the same
  text on integers, not a second description of the function. No C semantics is modelled,
  and no claim is made about the compiler or about the procedure call standard beyond the
  places of the three arguments, of the result and of the return address
  (`ClampI32.entry`). When `lo > hi` the C text still gives a result, and the theorems
  cover it (`run_crossed`, `run_crossed_at_lo`).
* The rows compare X0, the flags and the PC. The other registers, SP and the memory are
  covered by `ClampI32.returns`, `ClampI32.final_other` and `ClampI32.final_sp` only.

Proofs longer than a few lines: module `Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

open Silmaril.Process (Memory Region)

/-! ## Runs -/

/-- A retired step is one step of a run. -/
theorem MState.run_succ_of_step {m next : MState} (h : m.step = .retired next) (n : Nat) :
    Execution.run MState.stepOpt (n + 1) m = Execution.run MState.stepOpt n next :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.run_succ_of_step h n

/-! ## The fixture `sat_add_u32` -/

/-- The three words decode to `ADDS W0, W0, W1` (ADDS (shifted register), LSL #0, Arm ARM
C6.2.11), `CSINV W0, W0, WZR, CC` (C6.2.142) and `RET` with register 30 (C6.2.338). No
word gives `none`. -/
theorem satAddU32_decodes :
    satAddU32.words.map decode =
      [some (.addSubShifted .w32 .add true 0 0 1 .lsl 0),
       some (.condSelect .w32 .csinv 0 0 31 0b0011#4), some (.ret 30)] := by
  decide

/-! ## The C function as numbers -/

/-- As natural numbers, the C result is the sum capped at `2^32 - 1`: a saturating
addition. This is a statement about `satAddU32Spec` alone, in terms that do not use the
wrapped sum or the comparison of the C source. -/
theorem satAddU32Spec_toNat (a b : BitVec 32) :
    (satAddU32Spec a b).toNat = min (a.toNat + b.toNat) (2 ^ 32 - 1) :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.spec_toNat a b

namespace SatAddU32

/-- The memory of the examples is well-formed for the mapping granularity 4: one region of
12 bytes at `0x1000`, and each of its bytes has a value. So a fetch in it fails only for a
misaligned PC or for bytes that may not be executed (`fetch_eq_none_iff_of_wellFormed`). -/
theorem memory_wellFormed : memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `00 00 01 2b` at `0x1000` are the word `0x2b010000`, `ADDS W0, W0, W1`. -/
theorem fetch_0 : fetch memory 0x1000#64 = some 0x2b010000#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.fetch_0

/-- The bytes `00 30 9f 5a` at `0x1004` are `0x5a9f3000`, `CSINV W0, W0, WZR, CC`. -/
theorem fetch_4 : fetch memory 0x1004#64 = some 0x5a9f3000#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.fetch_4

/-- The bytes `c0 03 5f d6` at `0x1008` are `0xd65f03c0`, `RET`. -/
theorem fetch_8 : fetch memory 0x1008#64 = some 0xd65f03c0#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.fetch_8

/-- **The run is the three executed instructions in sequence.** From a register state `s`
whose PC is `base`, in the fixture's memory: if `Instr.exec` of the ADDS on the entry state
gives `m1`, of the CSINV on `m1` gives `m2`, and of the RET on `m2` gives `m3`, then a run
of three steps gives `m3`.

This is the fetch and decode part of the run and nothing else: it holds whatever the
registers hold, and says nothing about the values. The seven rows use it to reduce a run on
literals to three evaluations of `Instr.exec`. -/
theorem run_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 : MState}
    (adds : (Instr.addSubShifted .w32 .add true 0#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (csinv : (Instr.condSelect .w32 .csinv 0#5 0#5 31#5 0b0011#4).exec m1 = .retired m2)
    (ret : (Instr.ret 30#5).exec m2 = .retired m3) :
    Execution.run MState.stepOpt 3 ⟨s, memory⟩ = some m3 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.run_of_exec entered adds csinv ret

/-! ## All inputs -/

/-- **All inputs.** From every register state `s` whose PC is `base` and whose X30 is not
an address of the code, in the fixture's memory, `sat_add_u32` leaves its code after
exactly three instructions, to the address in X30, in the state `final s`: W0 is
`satAddU32Spec` of the entry W0 and W1, the PC is the entry X30, and the memory is
unchanged.

Nothing is assumed about the other registers, SP, the flags, or bits 63:32 of X0 and X1.
`outside` is needed: with X30 in the code, the PC after the RET would be in the code. -/
theorem returns (s : State) (entered : s.pc = base)
    (outside : ¬ satAddU32.Covers base (s.readX .w64 30#5)) :
    satAddU32.Returns base 3 ⟨s, memory⟩ ⟨final s, memory⟩ :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.returns s entered outside

/-- From every register state whose PC is `base`, three steps give `final s`. This is the
field `ran` of `returns`, without the hypothesis on X30. -/
theorem run_eq (s : State) (entered : s.pc = base) :
    Execution.run MState.stepOpt 3 ⟨s, memory⟩ = some ⟨final s, memory⟩ :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.run_eq s entered

/-! ## What the final state is -/

/-- All 64 bits of X0 at return: the C result of the entry W0 and W1, zero-extended. Bits
63:32 are zero whatever X0 and X1 held there at entry. -/
theorem final_x0 (s : State) :
    (final s).readX .w64 0#5 =
      (satAddU32Spec (s.readX .w32 0#5) (s.readX .w32 1#5)).setWidth 64 :=
  State.readX_writeX_w32 s (by decide) _

/-- Every register other than X0 is unchanged. For register 31 both sides are the zero
register. -/
theorem final_other (s : State) {r : Reg} (h : r ≠ 0#5) :
    (final s).readX .w64 r = s.readX .w64 r :=
  State.readX_writeX_other s h .w32 .w64 _

/-- The stack pointer is unchanged. -/
theorem final_sp (s : State) : (final s).sp = s.sp := by
  simp [final]

/-- The PC at return is the entry X30. -/
theorem final_pc (s : State) : (final s).pc = s.readX .w64 30#5 :=
  rfl

/-- The flags at return are those of Arm's arithmetic `AddWithCarry` on the entry W0 and W1
with carry-in 0 (`Spec.addWithCarry`; `shared_pseudocode.xml:41060-41070`): the flags of the
ADDS. CSINV and RET write no flag. -/
theorem final_nzcv (s : State) :
    (final s).nzcv = (Spec.addWithCarry (s.readX .w32 0#5) (s.readX .w32 1#5) false).2 :=
  congrArg Prod.snd (addWithCarry_eq_spec (s.readX .w32 0#5) (s.readX .w32 1#5) false)

/-! ## The entry of the examples -/

/-- `returns` at the entry state of the examples, for all 64-bit values of X0 and X1: the
PC of `entry` is `base`, and its X30 is `returnAddress` = `0x4000`, which is not an address
of the code. -/
theorem entry_returns (x0 x1 : BitVec 64) :
    satAddU32.Returns base 3 ⟨entry x0 x1, memory⟩ ⟨final (entry x0 x1), memory⟩ :=
  returns (entry x0 x1) rfl (by
    rw [show (entry x0 x1).readX .w64 30#5 = returnAddress from rfl]
    decide)

/-- **After the return, nothing more runs in the memory of the examples.** A step in the
state at return gives `fetchFault`: the PC is `returnAddress` = `0x4000`, and no region of
the fixture's memory is there. So a run of four steps from `entry x0 x1` does not exist.
This is a fact about the memory of the examples, which holds the three words and nothing
else; it says nothing about the function. -/
theorem step_after_return (x0 x1 : BitVec 64) :
    (⟨final (entry x0 x1), memory⟩ : MState).step = .fetchFault :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.step_at_return _ rfl

/-! ## Seven rows

Each row is a run on literals: X0 and X1 at entry, and all of X0, the flags N, Z, C, V and
the PC at return. Each proof is `run_of_exec`, then `decide` on the three evaluations of
`Instr.exec`. The `spec_` theorem beside a row is the C result for the same 32-bit
arguments. The module documentation says why these seven were chosen. -/

/-- `2 + 3 = 5`: no flag is set and the sum is returned. -/
theorem run_small :
    (Execution.run MState.stepOpt 3 ⟨entry 0x2#64 0x3#64, memory⟩).map observe =
      some ⟨0x5#64, ⟨false, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0x2#64 0x3#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_small`. -/
theorem spec_small : satAddU32Spec 0x2#32 0x3#32 = 0x5#32 := by decide

/-- `5 + 0 = 5`: with a zero argument the sum is the other argument, and nothing wrapped. -/
theorem run_zero_argument :
    (Execution.run MState.stepOpt 3 ⟨entry 0x5#64 0x0#64, memory⟩).map observe =
      some ⟨0x5#64, ⟨false, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0x5#64 0x0#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_zero_argument`. A source misread as `s <= a` would give
`0xFFFFFFFF` here. -/
theorem spec_zero_argument : satAddU32Spec 0x5#32 0x0#32 = 0x5#32 := by decide

/-- `0x7FFFFFFF + 1 = 0x80000000`: the signed sum overflows (V = 1) and the unsigned sum
does not (C = 0), so the sum is returned. -/
theorem run_signed_overflow :
    (Execution.run MState.stepOpt 3 ⟨entry 0x7FFFFFFF#64 0x1#64, memory⟩).map observe =
      some ⟨0x0000000080000000#64, ⟨true, false, false, true⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0x7FFFFFFF#64 0x1#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_signed_overflow`. -/
theorem spec_signed_overflow : satAddU32Spec 0x7FFFFFFF#32 0x1#32 = 0x80000000#32 := by
  decide

/-- `0xFFFFFFFE + 1 = 0xFFFFFFFF`: the largest sum that fits. C = 0, so the result is the
sum and not the saturation value, which is the same number. -/
theorem run_max_not_saturated :
    (Execution.run MState.stepOpt 3 ⟨entry 0xFFFFFFFE#64 0x1#64, memory⟩).map observe =
      some ⟨0x00000000FFFFFFFF#64, ⟨true, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0xFFFFFFFE#64 0x1#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_max_not_saturated`. -/
theorem spec_max_not_saturated : satAddU32Spec 0xFFFFFFFE#32 0x1#32 = 0xFFFFFFFF#32 := by
  decide

/-- `0xFFFFFFFF + 1` wraps to 0 (Z = 1, C = 1): the result saturates to `0xFFFFFFFF`. X0
enters as `0xDEADBEEF_FFFFFFFF`, and bits 63:32 of X0 are zero at return. -/
theorem run_saturated_zero :
    (Execution.run MState.stepOpt 3 ⟨entry 0xDEADBEEFFFFFFFFF#64 0x1#64, memory⟩).map
        observe =
      some ⟨0x00000000FFFFFFFF#64, ⟨false, true, true, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0xDEADBEEFFFFFFFFF#64 0x1#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_saturated_zero`: the arguments are the low 32 bits of X0 and
X1. -/
theorem spec_saturated_zero : satAddU32Spec 0xFFFFFFFF#32 0x1#32 = 0xFFFFFFFF#32 := by
  decide

/-- `0xFFFFFFFF + 2` wraps to 1 (Z = 0, C = 1): the result saturates. Z is 0 here, so a
select on NE in place of CC would keep the sum 1. X1 enters as `0x01234567_00000002`. -/
theorem run_saturated_nonzero :
    (Execution.run MState.stepOpt 3
        ⟨entry 0xFFFFFFFF#64 0x0123456700000002#64, memory⟩).map observe =
      some ⟨0x00000000FFFFFFFF#64, ⟨false, false, true, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0xFFFFFFFF#64 0x0123456700000002#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_saturated_nonzero`: the arguments are the low 32 bits of X0
and X1. -/
theorem spec_saturated_nonzero : satAddU32Spec 0xFFFFFFFF#32 0x2#32 = 0xFFFFFFFF#32 := by
  decide

/-- `0x80000000 + 0x80000000` wraps to 0 with C = 1 and V = 1: the result saturates. -/
theorem run_saturated_both_top :
    (Execution.run MState.stepOpt 3 ⟨entry 0x80000000#64 0x80000000#64, memory⟩).map
        observe =
      some ⟨0x00000000FFFFFFFF#64, ⟨false, true, true, true⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0x80000000#64 0x80000000#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_saturated_both_top`. -/
theorem spec_saturated_both_top :
    satAddU32Spec 0x80000000#32 0x80000000#32 = 0xFFFFFFFF#32 := by
  decide

end SatAddU32

/-! ## The fixture `clamp_i32` -/

/-- The seven words decode to `CMP W0, W1` and `CMP W0, W2` (SUBS (shifted register) with
`Rd = 31`, LSL #0; Arm ARM C6.2.465, alias CMP C6.2.97), `B.LT` with `imm19 = 4` (C6.2.34),
`CSEL W0, W0, W2, LE` (C6.2.138), `MOV W0, W1` (ORR (shifted register) with `Rn = 31`,
LSL #0; C6.2.302, alias MOV C6.2.282) and two `RET` with register 30 (C6.2.338). No word
gives `none`. -/
theorem clampI32_decodes :
    clampI32.words.map decode =
      [some (.addSubShifted .w32 .sub true 31 0 1 .lsl 0), some (.bCond 0b1011#4 4#19),
       some (.addSubShifted .w32 .sub true 31 0 2 .lsl 0),
       some (.condSelect .w32 .csel 0 0 2 0b1101#4), some (.ret 30),
       some (.logicalShifted .w32 .orr 0 31 1 .lsl 0), some (.ret 30)] := by
  decide

/-- On integers, `clampI32Spec` is the C text: `toInt` reads each 32-bit vector as a signed
(two's complement) number, the value of an `int`. This restates `clampI32Spec` without
`BitVec.slt`; it is not a second description of the function. -/
theorem clampI32Spec_toInt (x lo hi : BitVec 32) :
    (clampI32Spec x lo hi).toInt =
      if x.toInt < lo.toInt then lo.toInt else if hi.toInt < x.toInt then hi.toInt
        else x.toInt :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.spec_toInt x lo hi

namespace ClampI32

/-- The memory of the examples is well-formed for the mapping granularity 4: one region of
28 bytes at `0x1000`, and each of its bytes has a value. So a fetch in it fails only for a
misaligned PC or for bytes that may not be executed (`fetch_eq_none_iff_of_wellFormed`). -/
theorem memory_wellFormed : memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `1f 00 01 6b` at `0x1000` are the word `0x6b01001f`, `CMP W0, W1`. -/
theorem fetch_0 : fetch memory 0x1000#64 = some 0x6b01001f#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.fetch_0

/-- The bytes `8b 00 00 54` at `0x1004` are `0x5400008b`, `B.LT` to `0x1014`. -/
theorem fetch_4 : fetch memory 0x1004#64 = some 0x5400008b#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.fetch_4

/-- The bytes `1f 00 02 6b` at `0x1008` are `0x6b02001f`, `CMP W0, W2`. -/
theorem fetch_8 : fetch memory 0x1008#64 = some 0x6b02001f#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.fetch_8

/-- The bytes `00 d0 82 1a` at `0x100C` are `0x1a82d000`, `CSEL W0, W0, W2, LE`. -/
theorem fetch_c : fetch memory 0x100C#64 = some 0x1a82d000#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.fetch_c

/-- The bytes `c0 03 5f d6` at `0x1010` are `0xd65f03c0`, `RET`. -/
theorem fetch_10 : fetch memory 0x1010#64 = some 0xd65f03c0#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.fetch_10

/-- The bytes `e0 03 01 2a` at `0x1014` are `0x2a0103e0`, `MOV W0, W1`. -/
theorem fetch_14 : fetch memory 0x1014#64 = some 0x2a0103e0#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.fetch_14

/-- The bytes `c0 03 5f d6` at `0x1018` are `0xd65f03c0`, `RET`. -/
theorem fetch_18 : fetch memory 0x1018#64 = some 0xd65f03c0#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.fetch_18

/-- **The run when the branch is taken is four executed instructions in sequence.** From a
register state `s` whose PC is `base`, in the fixture's memory: if `Instr.exec` of
`CMP W0, W1` on the entry state gives `m1`, the condition LT holds on the flags of `m1`,
and `Instr.exec` of the B.LT, of `MOV W0, W1` and of the RET give `m2`, `m3` and `m4` in
turn, then a run of four steps gives `m4`.

The hypothesis `taken` is needed because the PC after the B.LT depends on the flags: with
it the third step is at `0x1014`. Apart from that this is the fetch and decode part of the
run: it holds whatever the registers hold. The rows of four steps use it to reduce a run on
literals to four evaluations of `Instr.exec`. -/
theorem run_taken_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 m4 : MState}
    (cmp : (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (taken : condHolds 0b1011#4 m1.core.nzcv = true)
    (blt : (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2)
    (mov : (Instr.logicalShifted .w32 .orr 0#5 31#5 1#5 .lsl 0#6).exec m2 = .retired m3)
    (ret : (Instr.ret 30#5).exec m3 = .retired m4) :
    Execution.run MState.stepOpt 4 ⟨s, memory⟩ = some m4 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.run_taken_of_exec entered cmp taken blt
    mov ret

/-- **The run when the branch is not taken is five executed instructions in sequence.** As
`run_taken_of_exec`, with the condition LT false on the flags after the first CMP: the
third step is at `0x1008`, and the five instructions are `CMP W0, W1`, the B.LT,
`CMP W0, W2`, `CSEL W0, W0, W2, LE` and the RET. The rows of five steps use it. -/
theorem run_notTaken_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 m4 m5 : MState}
    (cmpLo : (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (notTaken : condHolds 0b1011#4 m1.core.nzcv = false)
    (blt : (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2)
    (cmpHi : (Instr.addSubShifted .w32 .sub true 31#5 0#5 2#5 .lsl 0#6).exec m2 = .retired m3)
    (csel : (Instr.condSelect .w32 .csel 0#5 0#5 2#5 0b1101#4).exec m3 = .retired m4)
    (ret : (Instr.ret 30#5).exec m4 = .retired m5) :
    Execution.run MState.stepOpt 5 ⟨s, memory⟩ = some m5 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.run_notTaken_of_exec entered cmpLo
    notTaken blt cmpHi csel ret

/-! ### All inputs -/

/-- **All inputs.** From every register state `s` whose PC is `base` and whose X30 is not
an address of the code, in the fixture's memory, `clamp_i32` leaves its code after exactly
`steps s` instructions, to the address in X30, in the state `final s`: W0 is `clampI32Spec`
of the entry W0, W1 and W2, the PC is the entry X30, and the memory is unchanged.
`steps s` is 4 when `x < lo` as signed numbers and 5 when not.

Nothing is assumed about the other registers, SP, the flags, or bits 63:32 of X0, X1 and
X2, and nothing about the order of `lo` and `hi`. `outside` is needed: with X30 in the
code, the PC after the RET would be in the code. -/
theorem returns (s : State) (entered : s.pc = base)
    (outside : ¬ clampI32.Covers base (s.readX .w64 30#5)) :
    clampI32.Returns base (steps s) ⟨s, memory⟩ ⟨final s, memory⟩ :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.returns s entered outside

/-- From every register state whose PC is `base`, `steps s` steps give `final s`. This is
the field `ran` of `returns`, without the hypothesis on X30. -/
theorem run_eq (s : State) (entered : s.pc = base) :
    Execution.run MState.stepOpt (steps s) ⟨s, memory⟩ = some ⟨final s, memory⟩ :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.run_eq s entered

/-! ### What the final state is -/

/-- All 64 bits of X0 at return: the C result of the entry W0, W1 and W2, zero-extended.
Bits 63:32 are zero whatever X0, X1 and X2 held there at entry. -/
theorem final_x0 (s : State) :
    (final s).readX .w64 0#5 =
      (clampI32Spec (s.readX .w32 0#5) (s.readX .w32 1#5) (s.readX .w32 2#5)).setWidth 64 :=
  State.readX_writeX_w32 s (by decide) _

/-- Every register other than X0 is unchanged. For register 31 both sides are the zero
register. -/
theorem final_other (s : State) {r : Reg} (h : r ≠ 0#5) :
    (final s).readX .w64 r = s.readX .w64 r :=
  State.readX_writeX_other s h .w32 .w64 _

/-- The stack pointer is unchanged. -/
theorem final_sp (s : State) : (final s).sp = s.sp := by
  simp [final]

/-- The PC at return is the entry X30. -/
theorem final_pc (s : State) : (final s).pc = s.readX .w64 30#5 :=
  rfl

/-- The flags at return are those of Arm's arithmetic `AddWithCarry` (`Spec.addWithCarry`;
`shared_pseudocode.xml:41060-41070`) for the last CMP that ran, with the second operand
inverted and carry-in 1 (`subs_addsub_shift.xml:231-240`): on the entry W0 and W1 when
`x < lo`, and on the entry W0 and W2 when not. B.LT, MOV, CSEL and RET write no flag. -/
theorem final_nzcv (s : State) :
    (final s).nzcv =
      if below s then (Spec.addWithCarry (s.readX .w32 0#5) (~~~(s.readX .w32 1#5)) true).2
      else (Spec.addWithCarry (s.readX .w32 0#5) (~~~(s.readX .w32 2#5)) true).2 :=
  congrArg₂ (fun lo hi : NZCV => if below s then lo else hi)
    (congrArg Prod.snd (addWithCarry_eq_spec (s.readX .w32 0#5) (~~~(s.readX .w32 1#5)) true))
    (congrArg Prod.snd (addWithCarry_eq_spec (s.readX .w32 0#5) (~~~(s.readX .w32 2#5)) true))

/-! ### The entry of the examples -/

/-- `returns` at the entry state of the examples, for all 64-bit values of X0, X1 and X2:
the PC of `entry` is `base`, and its X30 is `returnAddress` = `0x4000`, which is not an
address of the code. -/
theorem entry_returns (x0 x1 x2 : BitVec 64) :
    clampI32.Returns base (steps (entry x0 x1 x2)) ⟨entry x0 x1 x2, memory⟩
      ⟨final (entry x0 x1 x2), memory⟩ :=
  returns (entry x0 x1 x2) rfl (by
    rw [show (entry x0 x1 x2).readX .w64 30#5 = returnAddress from rfl]
    decide)

/-- **After the return, nothing more runs in the memory of the examples.** A step in the
state at return gives `fetchFault`: the PC is `returnAddress` = `0x4000`, and no region of
the fixture's memory is there. This is a fact about the memory of the examples, which holds
the seven words and nothing else; it says nothing about the function. -/
theorem step_after_return (x0 x1 x2 : BitVec 64) :
    (⟨final (entry x0 x1 x2), memory⟩ : MState).step = .fetchFault :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32.step_at_return _ rfl

/-! ### Eleven rows

Each row is a run on literals: X0, X1 and X2 at entry, the number of steps, and all of X0,
the flags N, Z, C, V and the PC at return (`SatAddU32.Observed`). Each proof is
`run_taken_of_exec` or `run_notTaken_of_exec`, then `decide` on the evaluations of
`Instr.exec`. The `spec_` theorem beside a row is the C result for the same 32-bit
arguments. The module documentation says why these eleven were chosen. -/

/-- `clamp(-5, 0, 10) = 0`: `x < lo`, four steps, and MOV writes `lo`. The flags are those
of `-5 - 0`: `0xFFFFFFFB`, negative, no borrow, no overflow. X0 enters as
`0xDEADBEEF_FFFFFFFB` and X1 as `0x01234567_00000000`; bits 63:32 of X0 are zero at
return. -/
theorem run_below :
    (Execution.run MState.stepOpt 4
        ⟨entry 0xDEADBEEFFFFFFFFB#64 0x0123456700000000#64 0xA#64, memory⟩).map
        SatAddU32.observe =
      some ⟨0x0000000000000000#64, ⟨true, false, true, false⟩, 0x4000#64⟩ := by
  rw [run_taken_of_exec (s := entry 0xDEADBEEFFFFFFFFB#64 0x0123456700000000#64 0xA#64) rfl
    rfl (by decide) rfl rfl rfl]
  decide

/-- The C result for row `run_below`: the arguments are the low 32 bits of X0, X1 and X2.
An unsigned comparison would find `0xFFFFFFFB` above `hi` and give 10. -/
theorem spec_below : clampI32Spec 0xFFFFFFFB#32 0x0#32 0xA#32 = 0x0#32 := by decide

/-- `clamp(20, 0, 10) = 10`: `x > hi`, five steps, and CSEL writes `hi`. The flags are those
of `20 - 10`: `10`, no borrow. X2 enters as `0xCAFEF00D_0000000A`; bits 63:32 of X0 are
zero at return. -/
theorem run_above :
    (Execution.run MState.stepOpt 5
        ⟨entry 0x14#64 0x0#64 0xCAFEF00D0000000A#64, memory⟩).map SatAddU32.observe =
      some ⟨0x000000000000000A#64, ⟨false, false, true, false⟩, 0x4000#64⟩ := by
  rw [run_notTaken_of_exec (s := entry 0x14#64 0x0#64 0xCAFEF00D0000000A#64) rfl rfl
    (by decide) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_above`: the arguments are the low 32 bits of X0, X1 and X2. -/
theorem spec_above : clampI32Spec 0x14#32 0x0#32 0xA#32 = 0xA#32 := by decide

/-- `clamp(7, 0, 10) = 7`: in range, five steps, and CSEL keeps `x`. The flags are those of
`7 - 10`: `0xFFFFFFFD`, negative, with a borrow (C = 0). X0 enters as
`0x12345678_00000007`; bits 63:32 of X0 are zero at return. -/
theorem run_in_range :
    (Execution.run MState.stepOpt 5
        ⟨entry 0x1234567800000007#64 0x0#64 0xA#64, memory⟩).map SatAddU32.observe =
      some ⟨0x0000000000000007#64, ⟨true, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_notTaken_of_exec (s := entry 0x1234567800000007#64 0x0#64 0xA#64) rfl rfl
    (by decide) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_in_range`: the arguments are the low 32 bits of X0, X1 and
X2. -/
theorem spec_in_range : clampI32Spec 0x7#32 0x0#32 0xA#32 = 0x7#32 := by decide

/-- `clamp(0, 0, 10) = 0`: `x = lo`. LT does not hold after `CMP W0, W1` (Z = 1, N = V), so
five steps run, and the flags at return are those of `0 - 10`: `0xFFFFFFF6`, negative, with
a borrow. A B.LE would take the branch: four steps, and the flags of `0 - 0`. -/
theorem run_at_lo :
    (Execution.run MState.stepOpt 5 ⟨entry 0x0#64 0x0#64 0xA#64, memory⟩).map
        SatAddU32.observe =
      some ⟨0x0000000000000000#64, ⟨true, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_notTaken_of_exec (s := entry 0x0#64 0x0#64 0xA#64) rfl rfl (by decide) rfl rfl rfl
    rfl]
  decide

/-- The C result for row `run_at_lo`. -/
theorem spec_at_lo : clampI32Spec 0x0#32 0x0#32 0xA#32 = 0x0#32 := by decide

/-- `clamp(10, 0, 10) = 10`: `x = hi`. The flags are those of `10 - 10`: zero (Z = 1), no
borrow (C = 1). LE holds, and CSEL keeps `x`. -/
theorem run_at_hi :
    (Execution.run MState.stepOpt 5 ⟨entry 0xA#64 0x0#64 0xA#64, memory⟩).map
        SatAddU32.observe =
      some ⟨0x000000000000000A#64, ⟨false, true, true, false⟩, 0x4000#64⟩ := by
  rw [run_notTaken_of_exec (s := entry 0xA#64 0x0#64 0xA#64) rfl rfl (by decide) rfl rfl rfl
    rfl]
  decide

/-- The C result for row `run_at_hi`. -/
theorem spec_at_hi : clampI32Spec 0xA#32 0x0#32 0xA#32 = 0xA#32 := by decide

/-- `clamp(5, -10, 10) = 5`: `lo` is negative, `0xFFFFFFF6`. `5 - (-10) = 15` with a borrow
and no overflow, so LT does not hold; five steps. The flags are those of `5 - 10`:
`0xFFFFFFFB`, negative, with a borrow. -/
theorem run_negative_lo :
    (Execution.run MState.stepOpt 5 ⟨entry 0x5#64 0xFFFFFFF6#64 0xA#64, memory⟩).map
        SatAddU32.observe =
      some ⟨0x0000000000000005#64, ⟨true, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_notTaken_of_exec (s := entry 0x5#64 0xFFFFFFF6#64 0xA#64) rfl rfl (by decide) rfl
    rfl rfl rfl]
  decide

/-- The C result for row `run_negative_lo`. An unsigned comparison would find `5` below
`0xFFFFFFF6` and give `lo`. -/
theorem spec_negative_lo : clampI32Spec 0x5#32 0xFFFFFFF6#32 0xA#32 = 0x5#32 := by decide

/-- `clamp(-2^31, 1, 10) = 1`: `x - lo` overflows. `0x80000000 - 1 = 0x7FFFFFFF`: N = 0,
C = 1 (no borrow), V = 1. LT is N ≠ V, so the branch is taken; four steps. -/
theorem run_min_overflow :
    (Execution.run MState.stepOpt 4 ⟨entry 0x80000000#64 0x1#64 0xA#64, memory⟩).map
        SatAddU32.observe =
      some ⟨0x0000000000000001#64, ⟨false, false, true, true⟩, 0x4000#64⟩ := by
  rw [run_taken_of_exec (s := entry 0x80000000#64 0x1#64 0xA#64) rfl rfl (by decide) rfl rfl
    rfl]
  decide

/-- The C result for row `run_min_overflow`. -/
theorem spec_min_overflow : clampI32Spec 0x80000000#32 0x1#32 0xA#32 = 0x1#32 := by decide

/-- `clamp(2^31 - 1, -1, 10) = 10`: `x - lo` overflows the other way.
`0x7FFFFFFF - 0xFFFFFFFF = 0x80000000`: N = 1 and V = 1, so LT does not hold; five steps.
The flags at return are those of `0x7FFFFFFF - 10 = 0x7FFFFFF5`: no borrow. -/
theorem run_max_overflow :
    (Execution.run MState.stepOpt 5 ⟨entry 0x7FFFFFFF#64 0xFFFFFFFF#64 0xA#64, memory⟩).map
        SatAddU32.observe =
      some ⟨0x000000000000000A#64, ⟨false, false, true, false⟩, 0x4000#64⟩ := by
  rw [run_notTaken_of_exec (s := entry 0x7FFFFFFF#64 0xFFFFFFFF#64 0xA#64) rfl rfl
    (by decide) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_max_overflow`. -/
theorem spec_max_overflow : clampI32Spec 0x7FFFFFFF#32 0xFFFFFFFF#32 0xA#32 = 0xA#32 := by
  decide

/-- `clamp(5, 10, 0) = 10`: `lo > hi`. `x < lo`, so the branch is taken and `lo` is
returned; four steps. The flags are those of `5 - 10`. X1 enters as `0xAAAAAAAA_0000000A`;
bits 63:32 of X0 are zero at return. -/
theorem run_crossed :
    (Execution.run MState.stepOpt 4
        ⟨entry 0x5#64 0xAAAAAAAA0000000A#64 0x0#64, memory⟩).map SatAddU32.observe =
      some ⟨0x000000000000000A#64, ⟨true, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_taken_of_exec (s := entry 0x5#64 0xAAAAAAAA0000000A#64 0x0#64) rfl rfl (by decide)
    rfl rfl rfl]
  decide

/-- The C result for row `run_crossed`: the arguments are the low 32 bits of X0, X1 and
X2. -/
theorem spec_crossed : clampI32Spec 0x5#32 0xA#32 0x0#32 = 0xA#32 := by decide

/-- `clamp(-5, -10, 10) = -5`: `x` is negative and in range. `-5 - (-10) = 5`, no overflow,
so LT does not hold; five steps. The flags are those of `-5 - 10`:
`0xFFFFFFFB + 0xFFFFFFF5 + 1 = 0x1_FFFFFFF1`, so the result `0xFFFFFFF1` is `-15`, negative,
with no borrow (C = 1) and no overflow. LE holds, and CSEL keeps `x`. X0 enters as
`0xFFFFFFFF_FFFFFFFB` and is `0x00000000_FFFFFFFB` at return: bit 31 of the result is set
and bits 63:32 are zero. -/
theorem run_negative_in_range :
    (Execution.run MState.stepOpt 5
        ⟨entry 0xFFFFFFFFFFFFFFFB#64 0xFFFFFFF6#64 0xA#64, memory⟩).map SatAddU32.observe =
      some ⟨0x00000000FFFFFFFB#64, ⟨true, false, true, false⟩, 0x4000#64⟩ := by
  rw [run_notTaken_of_exec (s := entry 0xFFFFFFFFFFFFFFFB#64 0xFFFFFFF6#64 0xA#64) rfl rfl
    (by decide) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_negative_in_range`: the arguments are the low 32 bits of X0,
X1 and X2. An unsigned second comparison would find `0xFFFFFFFB` above `hi` and give 10. -/
theorem spec_negative_in_range :
    clampI32Spec 0xFFFFFFFB#32 0xFFFFFFF6#32 0xA#32 = 0xFFFFFFFB#32 := by decide

/-- `clamp(10, 10, 0) = 0`: `lo > hi` and `x = lo`. `10 - 10 = 0` gives Z = 1 and N = V, so
LT does not hold; five steps. The flags are those of `10 - 0`:
`0xA + 0xFFFFFFFF + 1 = 0x1_0000000A`, so the result is `10`, with no borrow (C = 1). LE
does not hold, and CSEL writes `hi` = 0. A B.LE in place of the B.LT would return `lo` = 10
in four steps. X2 enters as `0xBBBBBBBB_00000000`; all of X0 is zero at return. -/
theorem run_crossed_at_lo :
    (Execution.run MState.stepOpt 5
        ⟨entry 0xA#64 0xA#64 0xBBBBBBBB00000000#64, memory⟩).map SatAddU32.observe =
      some ⟨0x0000000000000000#64, ⟨false, false, true, false⟩, 0x4000#64⟩ := by
  rw [run_notTaken_of_exec (s := entry 0xA#64 0xA#64 0xBBBBBBBB00000000#64) rfl rfl
    (by decide) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_crossed_at_lo`: the arguments are the low 32 bits of X0, X1
and X2. A first test `x <= lo` in place of `x < lo` would give `lo` = 10. -/
theorem spec_crossed_at_lo : clampI32Spec 0xA#32 0xA#32 0x0#32 = 0x0#32 := by decide

end ClampI32

end Silmaril.Machine.AArch64
