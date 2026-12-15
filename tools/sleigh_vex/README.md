# Translate x86-64 functions from Ghidra SLEIGH to VEX

**Translated, unproved.** Select a code region in a local linked ELF or
supply x86-64 bytes at a load address. The tool returns one flat AMD64
[PyVEX](https://github.com/angr/pyvex) `IRSB` per instruction. It reads the
file without running it. Translation needs no Ghidra GUI, Lean build or angr
installation.

## Try it

Run from the repository root in Bash on x86-64 Linux. Tested with CPython 3.13,
GCC 14 and GNU binutils. Use a private temporary directory for the native
libraries' caches.

```bash
demo=$(mktemp -d)
export TMPDIR="$demo"
python3 -m venv "$demo/venv"
source "$demo/venv/bin/activate"
python -m pip install --only-binary=:all: -r tools/sleigh_vex/requirements.txt

# Compile the original example and inspect a signed comparison.
gcc -O2 -pie -fno-stack-protector tools/sleigh_vex/example.c -o "$demo/example"
python -m tools.sleigh_vex "$demo/example" --symbol adjust

# Save the loop that updates an array, then inspect the saved VEX.
python -m tools.sleigh_vex "$demo/example" --symbol fold --json > "$demo/fold.json"
python -m tools.sleigh_vex "$demo/fold.json" --read-json

# Recover the same region without symbols. VA and size can also be supplied in hex.
read -r va size < <(python -c 'import json,sys; d=json.load(sys.stdin); print(d["address"],d["size"])' < "$demo/fold.json")
strip --strip-all -o "$demo/stripped" "$demo/example"
python -m tools.sleigh_vex "$demo/stripped" --address "$va" --size "$size" --json > "$demo/by-va.json"
cmp "$demo/fold.json" "$demo/by-va.json"

# Raw slice after a two-byte file header. The first instruction starts at 0x4000.
printf '\x00\x00\x8d\x04\x37\xc3' > "$demo/sum.bin"
python -m tools.sleigh_vex "$demo/sum.bin" --raw --offset 2 --address 0x4000 --size 4
```

The last example has a 3-byte `LEA` at `0x4000` and a 1-byte `RET` at
`0x4003`. The latter loads the return address from guest memory, advances
`RSP` and ends with `Ijk_Ret`. Change `--size 4` to `--size 2` to see a
truncation error at `0x4000`. Errors go to stderr with a nonzero exit status.
No translated prefix is returned.

## Python API

```python
from tools.sleigh_vex import loads, translate, translate_file

program = translate(bytes.fromhex("8d0437 c3"), address=0x4000)
# For a file, use translate_file(path, symbol="fold") or
# translate_file(path, address=va, size=n). Add raw=True, offset=i for raw files.
restored = loads(program.json)
block = restored.blocks[0x4003]
assert block.typecheck() and block.jumpkind == "Ijk_Ret"
print(block)
```

`blocks` maps exact instruction VAs to real, mutable IRSBs. `json` is the
original checked snapshot. Editing a returned block does not update that
snapshot. Selection, lowering and IR validation failures raise `ValueError`.
Deliberate instruction or operation rejections use its `TranslationRejected`
subclass, with `address`, `instruction` and `reason` fields.

### State required at entry

Set the AMD64 guest PC to an instruction start, initialize live registers and
provide readable/writable little-endian guest RAM, including the return address
at `RSP`. Follow VEX `Exit` and `next` with their jump kinds. The caller
handles any destination outside the map, including fallthrough at the end.
Indirect targets require a runtime boundary check.

For FS- or GS-relative data, initialize the corresponding **64-bit guest
base** (`fs_const` or `gs_const` in archinfo) on entry and re-entry. Supply
guest RAM at the base plus the instruction's effective address, modulo 2⁶⁴.
For example, a read from `fs:[0x28]` loads from `fs_const + 0x28`. The tool
neither reads host thread state nor initializes thread-local storage (TLS).
The guest bases are read-only in these blocks.

Use **AMD64G_CC_OP_COPY** on entry and re-entry, including after an external
call. Set `cc_op = cc_dep2 = cc_ndep = 0`. Put the incoming arithmetic flag
bits in `cc_dep1` at positions CF 0, PF 2, AF 4, ZF 6, SF 7, OF 11. Zero
suffices for dead incoming flags. If another lifter left a lazy flags recipe,
materialize its flags before switching to these blocks. The IR assumes this
precondition without a runtime guard. It updates the bits written by raw
p-code, preserves the others and leaves the COPY recipe usable by VEX consumers.

## Coverage and limits

| Area | Accepted and checked | Limits |
| --- | --- | --- |
| ELF | Little-endian ELF64 `EM_X86_64`, `ET_EXEC` or `ET_DYN`. Select a unique defined, sized `STT_FUNC` or VA plus byte count. One unambiguous executable, file-backed `PT_LOAD` must cover the entire range. | VAs are link-time addresses, including for PIE. No relocation, dynamic linking, load bias, data initialization or function discovery. Use VA and size for stripped or zero-sized symbols. |
| Raw | Load address of the first selected byte, optional file offset and size. Defaults to the rest of the file. | For other formats, locate and prepare the code yourself. No automatic PE, Mach-O or relocatable-object loader. |
| Boundaries | Linear sweep of **every** selected byte, including padding and bytes after returns. Exact contiguous 1–15 byte IMarks. Direct targets inside the range must land on a mark. | The caller identifies code and the initial boundary. Data that happens to decode can look like code. Exclude inline tables and other data. No recursive discovery or overlapping instruction streams. |
| Scalar operations | GPR slices including high bytes, explicit extensions, arithmetic, wide multiply, logic, comparisons, shifts, rotates, parity, flag-dependent moves and branches. RAM loads/stores of 1, 2, 4 or 8 bytes, RIP-relative data and stack operations. | Every operand and op must be supported. Unsupported cases include division/traps, FP/SIMD, address-size overrides, atomic operations, string instructions, system effects and unknown registers. |
| FS/GS data | SLEIGH's `FS_OFFSET` and `GS_OFFSET` map to full-width guest base reads. Every RAM access in the instruction must use the matching base plus the effective address. | No base or selector changes, segment-prefixed control transfers, mixed stack and segment accesses, or overrides without a data access. Missing base mappings are rejected. |
| Control | Conditional exits at the p-code operation's position, loops, direct and indirect jumps and calls, stack returns. | Operand-size overrides on control transfers and relative **p-code op-index** branches such as those in BSF/BSR are rejected. SLEIGH models a call to the next PC as a push and ordinary branch. External destinations are preserved without following them. |
| Semantics | Successful, single-threaded raw p-code effects in ordinary RAM with stable code. `ENDBR64` is a no-op with CET disabled. | Flag updates and memory read counts can differ from x86. No fault, concurrency, MMIO or full ISA model. Do not rely on hardware equivalence or undefined flags. |

The pinned SLEIGH specification often omits AF updates, including on `ADD`.
Its implicit-count-one `SHR` clears OF even when the original high bit is set.
This can change the direction of a later flag-dependent branch. Some instructions read a
memory operand multiple times in p-code to calculate flags and the result,
even for a simple increment of a stack counter.
The lowering preserves those effects, including repeated RAM reads. It
rejects a `0x66` prefix anywhere in a control transfer's prefix sequence
because even a matching instruction length can hide a different indirect target.

[lower.py](lower.py) lists admitted mnemonics and operations. An admitted
mnemonic can still fail on a particular encoding, p-code sequence or width.
There is no partial result for an unknown op, `CALLOTHER`, missing temporary,
ambiguous mapping, decode disagreement or failed structural check.

## How it works

1. [pyelftools](https://github.com/eliben/pyelftools) selects file-backed bytes.
   [iced-x86](https://github.com/icedland/iced) checks decoding, lengths and
   control transfers and supplies display text. This catches truncated
   instructions that SLEIGH may decode with padding.
2. [pypcode](https://github.com/angr/pypcode) freshly translates each instruction
   at its VA using Ghidra's `x86:LE:64:default` language. The SHA-256 checks for
   the language and processor specs match the [codec exporter](../ghidra-varint/codec/regenerate.py).
   Only raw p-code supplies the VEX operations. No PyVEX byte lift is used.
3. [vex.py](vex.py) checks the integer IR subset, guest offsets, sequential SSA
   definitions, marks and edges, then calls `IRSB.typecheck()`.
   [sanity.py](sanity.py) rebuilds that IR in LibVEX and runs
   `sanityCheckIRSB` with flatness required and guest word type `Ity_I64`.
   Both translation and JSON import run these checks.

The JSON format `silmaril.sleigh-vex.amd64.copy.v1` records status, VA,
size, file offset (null for in-memory bytes), SHA-256 of the selected bytes,
and blocks with disassembly and the tagged VEX fields `addr`, `types`,
`stmts`, `next`, `jk` and `offsIP`. Use a reader that preserves 64-bit
integers. Import constructs VEX from these fields without lifting any bytes.
It checks structure only. It cannot authenticate the digest, assembly,
provenance or semantics of an edited document.
Regenerate JSON from the original code after translator or validation changes. Import cannot repair or authenticate older outputs.

The [verified SQLite bridge](../ghidra-varint/vex-ghidra/README.md) has
fixture-specific register sets, memory widths and return patterns. This tool
uses its single-instruction block design and
[tagged JSON vocabulary](../ghidra-varint/vex-ghidra/validate_pyvex.py) with
an independent lowering for arbitrary selected regions. Its versioned format
covers a subset of VEX. The Lean APIs and theorems are unchanged. They do not
certify this lowering, Python, SLEIGH, serialization or new inputs.

### Resource and trust boundary

Regular files up to 256 MiB, selected code up to 16 KiB, 4,096 instructions,
256 p-code ops per instruction including the mark, 2,048 VEX statements per
block, 150,000 total statements and 32 MiB of JSON. Addresses and the final
fallthrough must fit in 64 unsigned bits. ELF table and symbol counts are also
bounded in [region.py](region.py).

The Linux worker has a 60 s wall timeout, 45 s CPU limit, 1 GiB address-space
limit, bounded file output and no core dumps. It isolates SLEIGH and the C
sanity checker, which can abort and uses a private LibVEX arena reset API.
The caller reconstructs PyVEX objects from the bounded, checked result outside
those worker limits. Native dependencies and their caches are trusted. The
worker is **not a security sandbox**. Use trusted local files and a private
environment. Nothing evaluates the supplied program.

## Tests

```bash
# Selection, interchange and rejection tests with runtime dependencies alone.
python -m unittest -v tools.sleigh_vex.test_translation

# Additional test-only VEX consumer. Run both suites explicitly.
python -m pip install -r tools/sleigh_vex/requirements-test.txt
python -m unittest -v tools.sleigh_vex.test_translation tools.sleigh_vex.test_behavior
```

The tests compile [example.c](example.c) at `-O0` and `-O2`. angr interprets
the emitted IRSBs with byte lifting disabled and compares registers, flags,
return targets, stack and data memory against independent expectations.
Swapping distinct FS and GS bases checks segment-relative reads and writes.
Replacing a raw p-code constant changes the observed return from 9 to 42.
Both SQLite fixtures are checked against the Lean instruction spans and selected
length, put and get results. These are finite regression tests. Neither the
compiler outputs nor any caller-provided program is run natively.

### Optional static acceptance replay

[replay.py](replay.py) pins the public source paths and revisions, whole-file
sizes and SHA-256 digests, symbols, VAs and byte lengths. Use existing local
copies of `manysum`, `various_loops`, `debuglink` and
`decbench_bzip2_O2_noinline` in one directory outside the checkout. In a
clean checkout with the runtime dependencies installed, record the revision
and run the replay.

```bash
git rev-parse HEAD
python -m tools.sleigh_vex.replay /path/to/local-elfs
```

The script checks all four files and selected spans before measuring. It
selects five functions by symbol and the stripped `addNumbers` by VA and
length. It reports those **six** separately from **40** optimized bzip2
functions. The latter sample was fixed before testing, evenly spaced over 104
address-sorted spans of 1–2,048 bytes. It uses VAs because `myfeof` is
non-unique.

Acceptance requires translation of the entire span with PyVEX typechecking
and flat C LibVEX validation. The report includes each first rejection with
its location and counts by reason. Only `TranslationRejected` counts as a
rejection. File mismatches, limits, worker failures and invariant or validation
errors invalidate the run. Nothing is downloaded or executed. This optional replay
is separate from CI and the bundled tests. It measures static acceptance
only, without checking ISA behavior or estimating coverage of other programs.
