# AArch64 differential harness

Untrusted tooling for the differential check of the AArch64 model
(`Silmaril/Machine/AArch64`): run single A64 instructions on a real arm64 CPU, or on
`qemu-aarch64`, from a chosen start state, and record what happened as a *vector file*:
X0–X30, SP, PC, NZCV, the changed memory bytes, and whether the instruction retired,
faulted or hung. The native vectors in `data/aarch64/difftest/` are replayed in Lean
against the model's `step` (`Silmaril/Machine/AArch64/Difftest`), `check-vectors.sh` checks
their sha256 and the sources their header pins, and `make check` runs both. The library
imports nothing from here; it reads `cases.txt` for the case ids.

| File | Role |
|---|---|
| `cases.txt` | the cases: one instruction each, with its start state |
| `driver.c` | the static harness: runs every case in a forked child, prints the vector file |
| `gen.py` | `build` (check and assemble the cases, compile the harness) and `check-smoke` |
| `run.sh` | Docker wrapper: `build`, `qemu`, `check-smoke` |
| `native.sh` | runs a built harness natively on an arm64 Linux machine |
| `check-vectors.sh` | the native vectors' sha256, and their header's pins of these sources |

## Running

Everything that builds runs in the corpus toolchain image
`silmaril-corpus-toolchain:trixie-20251103` (built by `corpus/toolchain/image.sh`, never
pulled), with no network and these sources mounted read-only:

```
bash tools/aarch64-difftest/run.sh qemu > vectors.qemu.txt       # build, run under qemu
bash tools/aarch64-difftest/run.sh check-smoke vectors.qemu.txt  # prints ok <n> cases
bash tools/aarch64-difftest/run.sh build OUTDIR                  # OUTDIR/harness and .sha256
```

The harness is a static arm64 Linux binary, and the same sources give the same bytes. On an
arm64 Linux machine (for example a VM or a container on an Apple-silicon Mac), copy `harness`
and `native.sh` there and run

```
sh native.sh ./harness > vectors.native.txt
```

`native.sh` passes the binary's sha256 and `--oracle native`; the harness itself is
`harness --oracle <string> --harness-sha256 <64 hex>`. The qemu run is a smoke test of the
tool; the native run is the oracle.

## Case format (`cases.txt`)

A case is a block from `case <id>` to `end`; `#` lines are comments. For example:

```
case ldr-unaligned
  asm ldr x1, [x0]
  word f9400001
  x0 @d0+0x1
  page d0 rw- c0c1c2c3c4c5c6c7c8c9cacbcccdcecf
  expect retired
end
```

`asm` is one instruction (or `.inst 0x…` for a word the assembler cannot name) and `word`
its encoding; `gen.py build` assembles every `asm` with `aarch64-linux-gnu-as
-march=armv8-a` and fails if the word differs or the assembler prints anything (unless the
case says `allow-warning`). Optional lines: `pc`, `x0`…`x30`, `sp` (a value is hex, decimal
or `@<page>±0x<hex>`), `nzcv` (four bits N Z C V), `code` (the code page's permissions:
`r-x`, `r--`, `---`), `page <d0..d3> <---|r--|rw-> [<hex>]`, `expect`, `tagged`. The header
of `cases.txt` lists them. Every value is chosen by hand; there is no random stream.

`gen.py` also rejects, unless the case is `tagged`, a start PC outside the window below
(`fetch=` is read from the layout, known only there) and a RET, BR or BLR whose target
register holds an address outside the window; and always a BLR whose target is the start PC
(it would run twice and change X30 in between), and a start SP on the signal stack
`[0x71000000, 0x71010000]`. An instruction that moves SP onto the signal stack is not
supported.

Fixed layout, the same on every machine: the code page at `0x70000000`, the data pages `d0`
to `d3` at `0x70010000`, `0x70020000`, `0x70030000`, `0x70040000`, each 64 KiB (so 4K, 16K
and 64K page kernels all work). The code page holds the case word at offset 0 and the stop
word `brk #0xd1ff` (`d43a3fe0`) everywhere else; a data page holds the listed bytes, then
zeros. The window `[0x6ff00000, 0x70100000)` holds these pages and nothing else (checked
for every case). Registers not named are `0x003c3c3c00000000 + n`; SP is `0x70080000`
(16-aligned, not mapped); NZCV is `0000`.

## Vector file format

Header lines (`# key: value`): format, compiler, assembler and libc with their Debian
package versions, the build command, the sha256 of `cases.txt`, `driver.c`, `gen.py` and
the harness, the oracle (the qemu version, or `native`), kernel, CPU (`midr_el1`, or
`unknown`), page size, layout, the self-check result and the number of cases. Then one line
per case, in the order of `cases.txt`:

```
<id> in word=<8> pc=<16> sp=<16> nzcv=<1> x0=<16> … x30=<16> code=<perm> pages=<list> out <result>
```

with all hex lower-case and fixed width, and `<result>` one of

```
retired stop=<SIG> pc=<16> sp=<16> nzcv=<1> x0=<16> … x30=<16> mem=<changes>
fault <SIG> code=<si_code> addr=<16> esr=<16|none> fetch=<ok|bad> pc=<16> sp=<16> nzcv=<1>
      x0=<16> … x30=<16> mem=<changes>        (one line)
timeout pc=<16>
```

`mem=` lists every byte of every mapped data page that differs from its initial value, as
`<address>:<byte>` in address order, or `-`. A child that dies without a line gives
`<id> crash status=<hex>`, a setup failure `<id> error <what>`, and an unexpected stop
`… out error unexpected-stop <SIG> pc=<16>`. `check-smoke` rejects all three.

Before any case the harness checks itself: for each of the 16 NZCV values, flags written
through the signal frame are what `mrs x0, nzcv` reads (the register: C5.2.11, p. C5-998;
reading it at EL0: p. C5-999); a `nop` with
every default changes only the PC, by 4; a store to a read-only page gives SIGSEGV with
`SEGV_ACCERR` at the store address. If one fails, the file ends with
`# self-check: FAILED <what>` and no case lines.

## The result rule

A child maps the pages, sends itself SIGUSR1, and the handler writes the start state into
the signal frame (X0–X30, SP, PC, and NZCV in PSTATE bits 31:28); returning from the handler
runs the instruction. The first SIGTRAP, SIGSEGV, SIGBUS, SIGILL or SIGALRM (2 s) ends it:

* **retired**: the signal came at a PC other than the start PC, and either it is SIGTRAP at
  a 4-aligned PC in the code page that holds the stop word, or it is SIGSEGV or SIGBUS with
  `si_addr` = PC and the PC misaligned or inside the window (the fetch after a branch out of
  the code page faulted). The registers are the state after the instruction.
* **fault**: the signal came at the start PC: the instruction itself trapped or faulted (for
  a BRK, "The preferred return address is the address of the breakpoint instruction, not the
  next instruction", D2.7.3.2, p. D2-7295). `fetch=bad` means that, from the
  layout alone, the start PC is not 4-aligned or not in the executable code page; `esr=` is
  the frame's ESR record when the kernel gives one.
* **timeout**: SIGALRM; the instruction never reached a stop. A branch to the start PC runs
  the instruction again, which is why `b-self` (`b.eq .` taken) and `ret-self` (`ret` with
  X30 = the start PC) are `timeout`.
* anything else is an `error unexpected-stop` line, never `retired`.

## What the Lean model is expected to say

| Harness line | Lean `step` (the Lean replay) |
|---|---|
| `retired` | `retired`, with the same state |
| `fault SIGTRAP` at a BRK | `trapped imm`, the immediate of the word |
| `fault`, `fetch=bad` (SIGSEGV or SIGBUS) | `fetchFault` |
| `fault SIGSEGV`, `fetch=ok` | `dataFault` |
| `fault SIGBUS` at an SP-based access with SP not 16-aligned | `unsupported` (no claim) |
| `fault SIGILL` | `unsupported` (no claim) |
| `timeout` | `retired` with PC = the start PC and nothing else changed |

Lean `unsupported` is never counted as SIGILL: the model leaves out many words that a CPU
runs (SIMD, ADDS immediate, …), and their lines say `retired`.

## Linux settings relied on

* `SCTLR_EL1.A = 0`: "An unaligned access is performed" (B2.8.2.1.1, p. B2-312;
  D24.2.174, p. D24-9717). The unaligned cases test it.
* `SCTLR_EL1.SA0 = 1`: a load or store at EL0 with SP as the base and SP not 16-aligned
  raises an SP alignment fault (p. D24-9716); Linux sends SIGBUS.
* `TCR_EL1.TBI0 = 1`: "Top Byte ignored" (D24.2.193, p. D24-9917). The default registers
  have bits 63:55 clear, so this never changes a branch target except in the `tagged` cases.

## Known differences

* qemu-user does not check SP alignment: `ldr-sp-misaligned` and the like retire under qemu
  and give SIGBUS on a CPU (`expect qemu:retired native:SIGBUS`).
* qemu gives no ESR record (`esr=none`); a native run gives the ESR, and its EC tells a fetch
  (0x20, 0x22) from a data fault (0x24) and an SP alignment fault (0x26).
* `ldr-tagged` and `ret-tagged`: the CPU ignores the top byte (TBI0), the model does not
  (it says `dataFault`, or a tagged PC).
* SIMD and the other words the model leaves `unsupported` run on a CPU.
* `str-cross-ro` stores 8 bytes across a writable and a read-only page and faults: the bytes
  it may have written are UNKNOWN (D1.4.1.4, p. D1-7214), so they are recorded and nothing is
  claimed. Which byte's address the fault reports is not fixed either (D24.2.47, p. D24-8853).
* The writeback-overlap cases (`ldrb-wb-overlap` and others) are CONSTRAINED UNPREDICTABLE;
  their lines record one choice.
* There is no case for the last word of the address space: it cannot be mapped.

## What is not compared

The SIMD&FP registers, PSTATE bits other than NZCV, `si_code` (qemu and Linux differ, for
example `ILL_ILLOPN` and `ILL_ILLOPC`), the bytes of the code page, and the register state
of a `timeout`. Memory outside the data pages is not compared: a store to an address in no
data page of the case leaves no trace in `mem=`. A `fault` line records the registers, but the
model claims nothing about the state after a fault.

## Notes for the Lean replay

A well-formed Lean memory for a case needs every byte of every mapped 64 KiB page backed:
the code page with the case word at offset 0 and the stop word everywhere else, each data
page with its listed bytes and then zeros. `Litmus.regions` uses a 4-byte code region and
must not be reused as is.

## Credits

The ideas of a test SP swapped in for one instruction, fixed addresses, a forked child per
check and the `mrs nzcv` self-check come from arm64-hol (`SequentAI/arm64-hol` at
`763526283cc5184852479605b2915d6fe382f205`, BSD 3-Clause); no code was taken from it.
