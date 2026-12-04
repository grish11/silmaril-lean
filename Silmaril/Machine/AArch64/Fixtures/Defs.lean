module

public import Silmaril.Machine.AArch64.Step.Defs
public import Silmaril.Machine.AArch64.Memory.Image.Defs
public import Silmaril.Machine.Execution

/-!
# AArch64 fixtures: a compiled function, from its entry to its RET

A fixture is the list of instruction words of one compiled function, as pinned in
`tools/aarch64-difftest/fixtures/pinned/words.txt`. This module puts such a list in a
memory, says what it means that the function runs from its entry to its return, and gives
two fixtures, `sat_add_u32` and `clamp_i32`. The statements are in
`Silmaril.Machine.AArch64.Fixtures.Thms`.

## What is here

* `Fixture`: a name, the words, and where the words come from.
* `Fixture.codeRegion`, `Fixture.regions`, `Fixture.image`, `Fixture.memory`: the memory
  that holds the words at a base address, as an image
  (`Silmaril.Machine.AArch64.Memory.Image.Defs`), so that the kernel can check facts about
  it. Data regions and their bytes can be given beside the code.
* `Fixture.Covers`: an address is the address of a byte of the code.
* `Fixture.Returns`: the function runs from its entry to its return. See the next section.
* `satAddU32`: the three words of `sat_add_u32`. `satAddU32Spec`: its C source, written on
  32-bit vectors.
* `SatAddU32.base`, `SatAddU32.returnAddress`, `SatAddU32.memory`, `SatAddU32.entry`: the
  code address, the return address, the memory and the register state of the examples.
  `SatAddU32.final`: the register state at return, as a function of the state at entry.
  `SatAddU32.Observed`, `SatAddU32.observe`: what the concrete examples compare, for both
  fixtures.
* `clampI32`: the seven words of `clamp_i32`. `clampI32Spec`: its C source, written on
  32-bit vectors with signed comparisons.
* `ClampI32.base`, `ClampI32.returnAddress`, `ClampI32.memory`, `ClampI32.entry`: the code
  address, the return address, the memory and the register state of the examples.
  `ClampI32.below`: the first comparison of the C source, `x < lo`, on the state at entry.
  `ClampI32.steps`: the number of instructions from entry to return, 4 or 5.
  `ClampI32.final`: the register state at return, as a function of the state at entry.

## What "entry to RET" means

`f.Returns base n start final` says six things about a run of the machine
(`Silmaril.Machine.AArch64.Step.Defs`) that starts in `start`:

* `entered`: the PC of `start` is `base`, the address of the first word.
* `loaded`: the memory of `start` holds the fixture's words at `base`: for each `i`, a
  fetch at `base + 4 * i` gives word `i`.
* `ran`: `n` steps retire, one after the other, and the state after them is `final`. No
  step faults, traps or is `unsupported`.
* `inside`: before each of the `n` steps, the PC is the address of a byte of the fixture's
  code placed at `base`.
* `returned`: the PC of `final` is the value that X30 had in `start`.
* `outside`: that value is not the address of a byte of the code.

Together: the run starts at the first word, the first `n` program counters are in the code
and the next one is not. So the run leaves the code for the first time after exactly `n`
instructions, and it leaves it to the address that was in X30 at entry. "The X30
general-purpose register is used as the procedure call link register." (Arm ARM
DDI 0487 M.d, B1.2, p. B1-206.)

`outside` is a condition on the caller. If X30 held an address in the code, the PC after
the last instruction would again be in the code, and the run would not have left it.

What `Returns` does not say:

* It does not say that the last instruction is a RET. It says where the PC is after `n`
  instructions. That the third instruction of `sat_add_u32` is a RET is `satAddU32_decodes`
  of `Silmaril.Machine.AArch64.Fixtures.Thms`; that the fifth and the seventh instruction
  of `clamp_i32` are RETs is `clampI32_decodes`.
* It does not say which instructions ran. `clamp_i32` has two ways from its entry to a RET,
  of four and of five instructions, and `n` is the length of the one that was taken.
* `loaded` is about the memory of `start` only. No field says that the memory still holds
  the words before a later step. `SatAddU32.returns` and `ClampI32.returns` show more: the
  memory is the same in `start` and in `final`.
* It fits a leaf function only. A function that calls another one leaves its own code
  before it returns, and `inside` would be false.

## Where the arguments and the result are

That `a` is in W0, `b` in W1 and the result in W0 for `sat_add_u32`, and that `x` is in W0,
`lo` in W1, `hi` in W2 and the result in W0 for `clamp_i32`, is not part of the Arm
architecture. It is the procedure call standard: Procedure Call Standard for the Arm® 64-bit
Architecture (AArch64), release 2026Q3 (3rd November 2026). The rules are quoted at
`SatAddU32.entry`; `ClampI32.entry` applies them to three arguments.
That standard is cited for the places of the arguments, of the result and of the return
address only, and nowhere for what an instruction does.

## Limits, and what is not claimed

* `Fixture.Returns` speaks of the memory only in `loaded`, for the state at entry. See
  "What `Returns` does not say" above.
* The code address of the theorems about the two fixtures is fixed: `SatAddU32.base` and
  `ClampI32.base` are `0x1000`. Nothing is stated for another address.
* `satAddU32Spec` and `clampI32Spec` are the C sources transcribed by hand. No C semantics
  is modelled here, and no claim is made about the compiler.
* No tool compares the words written here with the pinned listing: they were copied by
  hand. `tools/aarch64-difftest/fixtures/build.sh --check` compares the listing with what
  the pinned compiler gives; it needs Docker and `make check` does not run it.
* `Fixture.Covers` counts in natural numbers: for a `base` so high that the code would pass
  `2^64`, it names no wrapped address. No theorem here uses such a `base`.
* The limits of the step apply: Armv8.0, EL0, no exceptions, no interrupts
  (`Silmaril.Machine.AArch64.Step.Defs`).
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

open Silmaril.Process (Memory Region)

/-! ## Fixtures -/

/-- The instruction words of one compiled function, with its name and provenance.

The words are those of `tools/aarch64-difftest/fixtures/pinned/words.txt`, in the order of
the listing: word `i` is the instruction at offset `4 * i` from the start of the function.
"A64 instructions have a fixed length of 32 bits and are always little-endian." (Arm ARM
DDI 0487 M.d, B2.9.2, p. B2-316.) -/
structure Fixture where
  /-- The name of the function in the pinned listing. -/
  name : String
  /-- The 32-bit instruction words, the one at the lowest address first. -/
  words : List (BitVec 32)
  /-- Where the words are pinned, and with which compiler and assembler. -/
  provenance : String

namespace Fixture

/-- The code: `4 * words.length` bytes at `base`, readable and executable, not writable.

The permissions are a choice of this model for a test memory. A fetch needs execute
permission only (`fetchWord` of `Silmaril.Machine.AArch64.Memory.Defs`). -/
def codeRegion (f : Fixture) (base : BitVec 64) : Region :=
  { base := base.toNat, size := 4 * f.words.length,
    permissions := { read := true, write := false, execute := true } }

/-- The regions of a memory that holds the fixture: the code region first, then the data
regions `data` as given. -/
def regions (f : Fixture) (base : BitVec 64) (data : List Region) : List Region :=
  f.codeRegion base :: data

/-- The bytes of a memory that holds the fixture: the bytes of the words at `base`, each
word least significant byte first (`wordsBytes`), in front of the data bytes `dataImage`.
The code block is first, so it hides data bytes at the same addresses. -/
def image (f : Fixture) (base : BitVec 64) (dataImage : Image) : Image :=
  (base.toNat, wordsBytes f.words) :: dataImage

/-- The memory that holds the fixture at `base`, with data regions and their bytes beside
the code; by default there are none. It is an `abbrev`, so that the rewriting step of the
recipe of `Silmaril.Machine.AArch64.Memory.Image.Thms` sees the image. -/
abbrev memory (f : Fixture) (base : BitVec 64) (data : List Region := [])
    (dataImage : Image := []) : Memory :=
  Image.memory (f.regions base data) (f.image base dataImage)

/-- `pc` is the address of a byte of the fixture's code placed at `base`. -/
def Covers (f : Fixture) (base pc : BitVec 64) : Prop :=
  base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + 4 * f.words.length

instance (f : Fixture) (base pc : BitVec 64) : Decidable (f.Covers base pc) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Entered at `start`, at the first word of the fixture placed at `base`, the run leaves
the fixture's code after exactly `n` instructions, to the address X30 held at entry, in
`final`.

The six fields are explained in the module documentation, "What "entry to RET" means",
which also says what `Returns` does not say: that the last instruction is a RET, that the
memory holds the words after the first step, and anything about a function that calls
another. X30 is the link register (Arm ARM B1.2, p. B1-206). -/
structure Returns (f : Fixture) (base : BitVec 64) (n : Nat) (start final : MState) :
    Prop where
  /-- The run starts at the first word: the PC of `start` is `base`. -/
  entered : start.core.pc = base
  /-- The memory of `start` holds the fixture's words at `base`: word `i` is fetched at
  `base + 4 * i`. -/
  loaded : ∀ (i : Nat) (h : i < f.words.length),
    fetch start.memory (base + BitVec.ofNat 64 (4 * i)) = some f.words[i]
  /-- `n` instructions retire, one after the other, and give `final`. -/
  ran : Execution.run MState.stepOpt n start = some final
  /-- Before each of the `n` steps the PC is an address of the code placed at `base`. -/
  inside : Execution.SafePrefixes MState.stepOpt (fun m => f.Covers base m.core.pc) n start
  /-- Then the PC is the value X30 had at entry: the return address. -/
  returned : final.core.pc = start.core.readX .w64 30#5
  /-- The return address is not in the fixture's code, so the run has left it. -/
  outside : ¬ f.Covers base final.core.pc

end Fixture

/-! ## The fixture `sat_add_u32` -/

/-- The fixture `sat_add_u32`: `ADDS W0, W0, W1` (`2b010000`), `CSINV W0, W0, WZR, CC`
(`5a9f3000`), `RET` (`d65f03c0`).

Source: `tools/aarch64-difftest/fixtures/pinned/words.txt`, function `sat_add_u32` of
`arith.o`, offsets `0x00`, `0x04` and `0x08`. That listing was made with
`aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0`, flags
`-O2 -fno-tree-loop-distribute-patterns`, and
`GNU assembler (GNU Binutils for Debian) 2.44`, from
`examples/elf-ladder/01-leaf-arith/arith.c:34-37`. `satAddU32_decodes` of
`Silmaril.Machine.AArch64.Fixtures.Thms` gives the three decoded instructions. -/
def satAddU32 : Fixture where
  name := "sat_add_u32"
  words := [0x2b010000#32, 0x5a9f3000#32, 0xd65f03c0#32]
  provenance :=
    "tools/aarch64-difftest/fixtures/pinned/words.txt, sat_add_u32 (arith.o); " ++
    "compiler aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0, " ++
    "flags -O2 -fno-tree-loop-distribute-patterns; " ++
    "assembler GNU assembler (GNU Binutils for Debian) 2.44"

/-- The C function, on 32-bit vectors: `u32 s = a + b; return s < a ? 0xffffffffu : s;`.

Source: `examples/elf-ladder/01-leaf-arith/arith.c:34-37`, transcribed by hand. `+` on
`BitVec 32` is the sum modulo `2^32` and `<` compares the vectors as unsigned numbers. The
result is the sum if it fits in 32 bits, and `0xFFFFFFFF` if it does not: the sum wrapped
exactly when it is below `a`. As natural numbers this is `min (a + b) (2^32 - 1)`
(`satAddU32Spec_toNat` of `Silmaril.Machine.AArch64.Fixtures.Thms`). `u32` is
`unsigned int` (`examples/elf-ladder/common/rt.h:14`), and `int` is 32 bits in both data
models of the procedure call standard (release 2026Q3, "Scope": "LP64: SysV-like variant
where int is 32-bit", "LLP64: Windows-like variant where int and long int are 32-bit"). -/
def satAddU32Spec (a b : BitVec 32) : BitVec 32 := if a + b < a then 0xFFFFFFFF#32 else a + b

namespace SatAddU32

/-- The address of the code in the examples: `0x1000`. A choice of this model. -/
def base : BitVec 64 := 0x1000#64

/-- The return address of the examples: `0x4000`, the value of X30 in `entry`. A choice of
this model; it is not an address of the code (`0x1000` to `0x100B`). -/
def returnAddress : BitVec 64 := 0x4000#64

/-- The memory of the examples: the three words at `base`, in one region of 12 bytes that
is readable and executable, and nothing else. It is an `abbrev`, so that the rewriting step
of the recipe sees the image. -/
abbrev memory : Memory := satAddU32.memory base

/-- X0 = `x0`, X1 = `x1`, X30 = `returnAddress`, PC = `base`; every other register, SP and
the flags zero. `a` is W0 and `b` is W1 (AAPCS64 A.1, C.9); bits 63:32 of X0 and X1 are
unspecified at entry, so they are parameters here.

Source for the places of the arguments: Procedure Call Standard for the Arm® 64-bit
Architecture (AArch64), release 2026Q3 (3rd November 2026), "Parameter passing rules".

* Rule A.1: "The Next General-purpose Register Number (NGRN) is set to zero."
* Rule C.9: "If the argument is an Integral or Pointer Type, the size of the argument is
  less than or equal to 8 bytes and the NGRN is less than 8, the argument is copied to the
  least significant bits in x[NGRN]. The NGRN is incremented by one."
* Stage C, introduction: "When an argument is assigned to a register any unused bits in the
  register have unspecified value."
* "Result return": "the result is returned in the same registers as would be used for such
  an argument."
* Table "General-purpose registers and AAPCS64 usage": r0…r7 are "Parameter/result
  registers", r30 is "LR", "The Link Register."

So the first argument `a`, a 32-bit unsigned integer, is the low 32 bits of X0, the second
argument `b` is the low 32 bits of X1, and the result is the low 32 bits of X0. The upper
halves of X0 and X1 can hold anything at entry, so `entry` takes all 64 bits of both. That
X30 holds the address to return to is the use of the link register; here it is
`returnAddress`.

The zeros in the other registers, in SP and in the flags are a choice for the examples. The
all-inputs theorem `SatAddU32.returns` does not use `entry`: it holds for every state whose
PC is `base` and whose X30 is not an address of the code. -/
def entry (x0 x1 : BitVec 64) : State :=
  ((({ regs := fun _ => 0#64, sp := 0#64, pc := base,
       nzcv := ⟨false, false, false, false⟩ } : State).writeX .w64 0#5 x0).writeX .w64 1#5
    x1).writeX .w64 30#5 returnAddress

/-- The state at return, from the state `s` at entry: W0 written with `satAddU32Spec` of the
entry W0 and W1 (a 32-bit write), flags those of the ADDS, PC = entry X30.

The write is `X{32}(0) = …`, which clears bits 63:32 of X0 (Arm ARM C1.2.6.1, p. C1-351).
The flags are those of `AddWithCarry{32}(W0, W1, '0')` (`adds_addsub_shift.xml:227-236`):
CSINV and RET write no flag. Every other register and SP are those of `s`. -/
def final (s : State) : State :=
  ((s.writeX .w32 0#5 (satAddU32Spec (s.readX .w32 0#5) (s.readX .w32 1#5))).setNZCV
    (addWithCarry (s.readX .w32 0#5) (s.readX .w32 1#5) false).2).setPC (s.readX .w64 30#5)

/-- What the rows compare at return: all of X0, the flags, the PC. Plain values, so `decide`
compares them. A register state holds a function, so two states are not compared by
`decide`. The other registers, SP and the memory are not in it; for them see
`SatAddU32.final_other`, `SatAddU32.final_sp` and `SatAddU32.returns`. The rows of
`clamp_i32` compare the same three values and use this structure; for the rest see
`ClampI32.final_other`, `ClampI32.final_sp` and `ClampI32.returns`. -/
structure Observed where
  /-- All 64 bits of X0. -/
  x0 : BitVec 64
  /-- The flags N, Z, C, V. -/
  nzcv : NZCV
  /-- The program counter. -/
  pc : BitVec 64
deriving DecidableEq, Repr

/-- The observation of a machine state: X0 read at 64 bits, the flags, the PC. -/
def observe (m : MState) : Observed := ⟨m.core.readX .w64 0#5, m.core.nzcv, m.core.pc⟩

end SatAddU32

/-! ## The fixture `clamp_i32` -/

/-- The fixture `clamp_i32`, seven words:

| offset | word | instruction |
|---|---|---|
| `0x00` | `6b01001f` | `CMP W0, W1` |
| `0x04` | `5400008b` | `B.LT` to offset `0x14` |
| `0x08` | `6b02001f` | `CMP W0, W2` |
| `0x0c` | `1a82d000` | `CSEL W0, W0, W2, LE` |
| `0x10` | `d65f03c0` | `RET` |
| `0x14` | `2a0103e0` | `MOV W0, W1` |
| `0x18` | `d65f03c0` | `RET` |

There are two ways from the entry to a RET. If `x < lo` as signed numbers, the B.LT is
taken and four instructions run: CMP, B.LT, MOV, RET. If not, five run: CMP, B.LT, CMP,
CSEL, RET.

Source: `tools/aarch64-difftest/fixtures/pinned/words.txt`, function `clamp_i32` of
`arith.o`, offsets `0x00` to `0x18`. That listing was made with
`aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0`, flags
`-O2 -fno-tree-loop-distribute-patterns`, and
`GNU assembler (GNU Binutils for Debian) 2.44`, from
`examples/elf-ladder/01-leaf-arith/arith.c:17-21`. `clampI32_decodes` of
`Silmaril.Machine.AArch64.Fixtures.Thms` gives the seven decoded instructions. -/
def clampI32 : Fixture where
  name := "clamp_i32"
  words := [0x6b01001f#32, 0x5400008b#32, 0x6b02001f#32, 0x1a82d000#32, 0xd65f03c0#32,
    0x2a0103e0#32, 0xd65f03c0#32]
  provenance :=
    "tools/aarch64-difftest/fixtures/pinned/words.txt, clamp_i32 (arith.o); " ++
    "compiler aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0, " ++
    "flags -O2 -fno-tree-loop-distribute-patterns; " ++
    "assembler GNU assembler (GNU Binutils for Debian) 2.44"

/-- The C function, on 32-bit vectors:
`if (x < lo) return lo; if (x > hi) return hi; return x;`.

Source: `examples/elf-ladder/01-leaf-arith/arith.c:17-21`, transcribed by hand. The three
arguments and the result are `int`, which is 32 bits in both data models of the procedure
call standard (release 2026Q3, "Scope"; quoted at `satAddU32Spec`), and signed (Table 3,
"Mapping of C & C++ built-in data types": `[signed] int` is a "signed word"). `BitVec.slt`
compares two vectors as signed (two's complement) numbers, so `x.slt lo` is the C `x < lo`
and `hi.slt x` is the C `x > hi`. The comparisons are in the order of the source: when
`lo > hi` and both hold, the result is `lo`. On integers this is `clampI32Spec_toInt` of
`Silmaril.Machine.AArch64.Fixtures.Thms`. -/
def clampI32Spec (x lo hi : BitVec 32) : BitVec 32 :=
  if x.slt lo then lo else if hi.slt x then hi else x

namespace ClampI32

/-- The address of the code in the examples: `0x1000`. A choice of this model. -/
def base : BitVec 64 := 0x1000#64

/-- The return address of the examples: `0x4000`, the value of X30 in `entry`. A choice of
this model; it is not an address of the code (`0x1000` to `0x101B`). -/
def returnAddress : BitVec 64 := 0x4000#64

/-- The memory of the examples: the seven words at `base`, in one region of 28 bytes that
is readable and executable, and nothing else. It is an `abbrev`, so that the rewriting step
of the recipe sees the image. -/
abbrev memory : Memory := clampI32.memory base

/-- X0 = `x0`, X1 = `x1`, X2 = `x2`, X30 = `returnAddress`, PC = `base`; every other
register, SP and the flags zero. `x` is W0, `lo` is W1 and `hi` is W2 (AAPCS64 A.1, C.9);
bits 63:32 of X0, X1 and X2 are unspecified at entry, so they are parameters here.

Source for the places of the arguments: Procedure Call Standard for the Arm® 64-bit
Architecture (AArch64), release 2026Q3 (3rd November 2026), "Parameter passing rules". The
rules are quoted at `SatAddU32.entry`. Rule A.1 starts the register number NGRN at zero,
and rule C.9 copies an integral argument of at most 8 bytes "to the least significant bits
in x[NGRN]" and then: "The NGRN is incremented by one." So the three `int` arguments `x`,
`lo` and `hi` are the low 32 bits of X0, X1 and X2, in this order; the result is the low 32
bits of X0 ("Result return"); and X30 holds the address to return to, here `returnAddress`.

The zeros in the other registers, in SP and in the flags are a choice for the examples. The
all-inputs theorem `ClampI32.returns` does not use `entry`: it holds for every state whose
PC is `base` and whose X30 is not an address of the code. -/
def entry (x0 x1 x2 : BitVec 64) : State :=
  (((({ regs := fun _ => 0#64, sp := 0#64, pc := base,
        nzcv := ⟨false, false, false, false⟩ } : State).writeX .w64 0#5 x0).writeX .w64 1#5
    x1).writeX .w64 2#5 x2).writeX .w64 30#5 returnAddress

/-- The first comparison of the C source on the state `s` at entry: `x < lo`, with `x` = W0
and `lo` = W1 read as signed 32-bit numbers. It says which way the run goes: the B.LT at
offset `0x04` is taken exactly when it is `true`. -/
def below (s : State) : Bool := (s.readX .w32 0#5).slt (s.readX .w32 1#5)

/-- The number of instructions from entry to return: 4 when `x < lo` (CMP, B.LT, MOV, RET),
and 5 when not (CMP, B.LT, CMP, CSEL, RET). -/
def steps (s : State) : Nat := if below s then 4 else 5

/-- The state at return, from the state `s` at entry: W0 written with `clampI32Spec` of the
entry W0, W1 and W2 (a 32-bit write), flags those of the last CMP that ran, PC = entry X30.

The write is `X{32}(0) = …`, which clears bits 63:32 of X0 (Arm ARM C1.2.6.1, p. C1-351);
it is the write of the MOV when `x < lo`, and of the CSEL when not. The flags differ with
the way taken. When `x < lo`, only `CMP W0, W1` ran, and the flags are those of
`AddWithCarry{32}(W0, NOT W1, '1')` (`subs_addsub_shift.xml:231-240`). When not,
`CMP W0, W2` ran after it, and the flags are those of `AddWithCarry{32}(W0, NOT W2, '1')`.
B.LT, MOV, CSEL and RET write no flag. Every other register and SP are those of `s`. -/
def final (s : State) : State :=
  ((s.writeX .w32 0#5
      (clampI32Spec (s.readX .w32 0#5) (s.readX .w32 1#5) (s.readX .w32 2#5))).setNZCV
    (if below s then (addWithCarry (s.readX .w32 0#5) (~~~(s.readX .w32 1#5)) true).2
      else (addWithCarry (s.readX .w32 0#5) (~~~(s.readX .w32 2#5)) true).2)).setPC
    (s.readX .w64 30#5)

end ClampI32

end Silmaril.Machine.AArch64
