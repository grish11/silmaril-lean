# Wax full target: binary decoder

This track reads back the binary encoding of the full Wax target: the extended
WebAssembly syntax `Full.Compile.Target` of
[Wax full lowering](wasm-wax-full-lowering.md) (track T1, pull request #7691). The
reference is the binary reader `src/lib-wasm/wasm_parser.ml` of
[ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
`v0.3.0` (commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`, Apache-2.0). The goal is
byte-exact round trips of full-feature modules (C6/C7) without first restricting them
to the Core-only `Silmaril.Wasm.Module`.

Out of scope:

- the certified Core decoder `Binary.Core.Decode`;
- the decompiler's input wrapper (pull request #7689);
- the module writer (track T2);
- the `name` section reader, which belongs to a separate task.

## Modules

| Module | Contents |
| --- | --- |
| `Full.Compile.Binary.Decode.Ops.Defs` | One complete list per operator family. The decoder's lookup `ofCode` searches it with the encoder's own table (`unOpCode`, `vecBinOpCode`, …), so the two cannot drift. |
| `Full.Compile.Binary.Decode.Ops.Thms` | Each list is complete (case analysis). `ofCode` inverts the encoder's table (kernel `decide`). Readback corollaries per family: `vecBinOpCode op = some c → ofCode … c = some op`. |
| `Full.Compile.Binary.Decode.Defs` | The reader, described below. |
| `Full.Compile.Binary.Decode.Tests` | Checked readback laws against the T1 writers, normalization cases, and error cases. |
| `Full.Compile.Binary.Decode.Corpus.{Data,Tests}` | Upstream corpus fixture and its readback. |

### The reader

The reader is a state monad `Dec` over a byte cursor. It reads:

- LEB128 with `⌈N/7⌉`-byte and range limits, using the algorithm of `Binary.Core.Decode.readU`/`readS`;
- value, reference, heap, storage and field types;
- limits;
- global and table types;
- function, struct, array and `cont` composite types, with `describes`/`descriptor` clauses;
- subtypes and recursion groups;
- `memarg`, block types, catch and `on` clauses, cast flags;
- every instruction of `Target.Instr` on `Spelling.binary`, including `0xFB`, `0xFC`, `0xFD` and `0xFE`;
- `expr`.

The entry points are `run`, `instrsOf` and `exprOf`. They require the whole input to be
consumed and every hint to be attached.

### Covered families

Each target family keeps its own fields. None is folded into a Core-only form.

- **Threads.** The `shared` limits bit (`0x02`), and all 66 `0xFE` operations read
  through `Target.Atomics.ofOpcode?`, plus `atomic.fence` with its reserved `0x00`
  byte.
- **Custom page sizes.** Limits bit `0x08`, for memories only, with the `u32` exponent.
  memory64 is bit `0x04`, and limits and offsets are `u64`.
- **Descriptors and exact references.**
  - Heap type `0x62 u32` gives `HeapType.exact`.
  - `0x4C x` gives `describes` and `0x4D x` gives `descriptor`.
  - `0xFB 0x20`–`0x26` are the descriptor instructions.
- **Wide arithmetic.** `0xFC 0x13`–`0x16`.
- **Stack switching.**
  - The `cont` composite type `0x5D` must name a type index. Any other heap type is the
    error `contNotTypeIndex`.
  - Heap types `cont` and `nocont`.
  - Instructions `0xE0`–`0xE6`, with resume tables.
- **Legacy exception handling.** `try` with `catch`* and an optional `catch_all`, next to
  `try_table`. `delegate` (`0x18`) has no target constructor and gives the error
  `delegate`.
- **Hints.** The caller passes `(offset, Hints)` pairs, read from the
  `metadata.code.{branch_hint,instr_freq,call_targets}` sections, along with the
  `origin` of the body. With `origin` set to the size of the locals vector, offsets are
  body-relative as upstream writes them. Each instruction whose offset carries hints is
  wrapped in `hinted` nodes, outermost first, which inverts the encoder's hint
  collection. A hint that lands on no instruction start is the error `orphanHint`.

### Decoding is not validation

A successful decode means only that the bytes are well formed. Indices are not
resolved, types are not checked, and feature gating is the validator's job (track T5).

The decoder accepts some well-formed but invalid encodings that the T1 encoder refuses:

- a lane index at or above the lane count;
- a `shuffle` lane of 32 or more.

So the readback domain is the encoder's success domain, not every decodable input.

Every error is an `ErrorKind` with the input offset where it was detected:

- `unexpectedEnd what`
- `lebTooLong` and `lebOutOfRange` (field width)
- `unknownOpcode prefix code`
- `badValType`, `badHeapType`, `badCompType`, `contNotTypeIndex`, `tooManySupertypes`
- `badBlockType`, `badMutability`, `badLimitsFlags`, `badPageSize`, `badMemArgFlags`
- `badCastFlags`, `badCatchKind`, `badOnClause`, `badFenceByte`
- `badTerminator found expected`, `delegate`
- `badUtf8`, `orphanHint`, `trailingBytes`

### Normalization

The decoder sends a byte sequence to a single target value. Re-encoding gives the
encoder's canonical bytes, which differ from the input only in these cases:

- non-minimal LEB128, including padded prefix sub-opcodes;
- `0x63 ht` for a nullable abstract reference;
- an explicit empty `else`;
- a `memarg` with bit 6 set and memory 0;
- `0x4F 0x00` (final, no supertypes);
- a one-member `0x4E` recursion group.

Type and parameter names come back as `none`, since the binary format does not carry
them. The `name` section is read separately.

### Differences from upstream's reader

The rejection classes are the same as upstream's: limits flags, page size exponent
above 64, `memarg` flags of 128 or more, cast flags, single-byte value-type
discriminators, and `delegate`. Two cases are stricter or more precise than upstream:

- A negative `s33` block type that is not a value type is an error. Upstream keeps it as
  a negative type use.
- Every failure is a typed error with an offset, not an exception carrying a string.

## Evidence

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Ops.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Corpus.Tests
```

- **Ops readback (proved).** Every operator family is complete, and the decoder's
  lookup inverts the encoder's table.
- **T1 goldens.** The nine reference-compiler function bodies of
  `Full.Binary.Tests` decode, and re-encode to the same bytes. The branch-hint body
  gets its hints back at body offsets 5 and 10.
- **Every operator through the full decoder.** This covers each `unOp`, `binOp`, vector
  operator, load and store, lane operation, and all 66 atomics. Each one the encoder
  accepts decodes to the same operator.
- **Every instruction family.** For each family, encoding, decoding with the recorded
  hints and re-encoding gives the same bytes and hints. Hints on structured
  instructions and inside their bodies are included.
- **Types.** Sample types and limits decode back to themselves, up to names. The
  samples cover function, struct and array types with packed fields, `cont`,
  `describes`/`descriptor`, rec groups, shared, page-size and memory64 limits, table
  and global types.
- **Upstream corpus.** `tests/wax-full/decode/corpus.py` compiles every `.wat`/`.wax`
  file under upstream's `test/` with the checksum-verified `v0.3.0` release binary
  (`-X custom-descriptors -X compact-import-section`). 299 of the 790 files compile;
  the rest are negative tests. From these it keeps the distinct items: 133 type
  sections, 10 memory sections and 591 function bodies. Each decodes and re-encodes
  byte for byte.
  - The bodies include 14 with atomics, 22 with stack switching, 6 with wide
    arithmetic, 10 with legacy `try`, 13 with `try_table`, and 2 with descriptor
    instructions.
  - The type sections include 11 with `cont` types and 2 with descriptor clauses.
  - The memory sections include shared and custom-page-size memories.

  To regenerate the fixture:

  ```sh
  python3 -I tests/wax-full/decode/corpus.py path/to/wax-linux-x86_64 path/to/wax-src \
    Silmaril/Wasm/Wax/Full/Compile/Binary/Decode/Corpus/Data.lean
  ```

## Integration prerequisites

1. **T1 (#7691) must merge first.** This branch is stacked on
   `wax/full-target-encoder` and imports only its public headers: `Target.*`,
   `Binary.Encode.Defs` and `Binary.Leb.Defs`. If T1 renames constructors or opcode
   table functions, `Decode.Ops` follows.
2. **T2 module shape (next increment).** The section reader and module glue will be
   built on T2's module record once it is published. That covers:
   - the section order;
   - the data count section;
   - imports, including compact groups `0x7F`/`0x7E` and exact function imports
     `0x20`;
   - tables with initializer expressions;
   - the `metadata.code.*` sections that produce the hint tables this decoder
     consumes.

   No module record is defined here, to avoid competing with T2. The type, limits,
   global, table and `expr` readers are the pieces that glue will use.
3. **Name section.** It is parsed by the separate name reader, never by this decoder.
4. **LEB128 readback proof.** `readU`/`readS` use the algorithm of
   `Binary.Core.Decode.readU`/`readS`, whose soundness against the `UN`/`SN` grammar is
   proved in `Binary/Core/Decode/Leb.lean`. The generic law that they read back the
   writer's `uleb n`/`sleb i` belongs to the LEB proof lane and is not duplicated here.
   With that law, the opcode-table theorems above extend to per-instruction readback
   theorems.

## Note for T1

In the binary instance, `Instr.memoryInit` and `Instr.tableInit` hold upstream's binary
operand order: the segment comes first (`text_to_binary.ml`: "binary order is (data,
memory)"). The encoder writes them in that order. The constructor field names
(`mem data`, `t e`) describe the text order. The decoder follows the encoder, so
readback holds, but the names are misleading for the binary instance.
