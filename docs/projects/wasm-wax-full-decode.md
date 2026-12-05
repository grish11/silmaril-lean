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

## Whole-module decoding

`Decode.Module.decodeModule` reads a binary into the shared module shape `Target.Output`
of pull request #7704 (payload, metadata, encoding). Next to the `Output`, it returns:

- `layout`: every section's id and, for a custom section, its name, in input order;
- `extras`: custom sections kept verbatim, with their offsets;
- `outside`: input the shape cannot hold;
- `normalized`: input the shape holds, but that the writer would write differently.

It is structural only. The checks it makes are the ones the binary format makes. It
does not import the target validator (#7705); validation is a separate step.

| Module | Contents |
| --- | --- |
| `Decode.Sections.{Defs,Thms}` | Header check and section framing (`splitModule`), on byte lists. Proved readback laws (below). |
| `Decode.Module.Defs` | Payload decoders for sections 1–13, the section policy, code metadata, `decodeModule`. |
| `Decode.Module.Tests` | The writer's golden module (upstream bytes) and its single-section mutations, with exact offsets. |
| `Decode.Module.Corpus.{Data,Tests}` | The independent corpus of #7729: 118 modules. |

### Section policy

- **Order.** Non-custom sections may appear at most once each, in the order 1, 2, 3, 4,
  5, 13, 6, 7, 8, 9, 12, 10, 11. A misplaced or repeated section is `sectionOrder id
  previous`. An id above 13 is `unknownSection`.
- **Exact sizes.** A payload must be consumed exactly (`sectionSizeMismatch id size
  consumed`). A payload that runs past the end of the module is `sectionOverrun`.
- **Cross-section checks.** Function and code counts must agree
  (`functionCodeMismatch`), and the data count must match the data section
  (`dataCountMismatch`). A data count that is absent while there is data, or present
  without data, is a `normalized` entry, because the writer always writes it exactly
  when there is data.
- **`name`.** Read with the repository's `Binary.Names.readNameData` (#7707), not a
  reader of its own.
  - Broken subsection framing is the error `nameSection`.
  - Each subsection that reader skips is reported as `outside nameIssue`.
  - A second `name` section is kept in `extras` and reported.
- **`target_features`.** Read into `Metadata.targetFeatures`. A repeated section is
  concatenated, as upstream does, and reported.
- **Hints.** The `metadata.code.{branch_hint,instr_freq,call_targets,compilation_priority}`
  sections are read into `Metadata.code`. Body offsets are matched to instruction
  starts, then converted to the shape's instruction ordinals with `Target.detachHints`.
  Errors:
  - a hint section after the code section: `metadataAfterCode`, as upstream;
  - a function without a body: `hintFunction`;
  - an offset inside an instruction: `hintOffset function offset`, at the module
    offset of that byte;
  - a section repeated, or an offset repeated within one section: `duplicateHint`.

  Hints from different sections at one offset merge.
  - Reported in `outside`: a payload tail past the value, which is dropped under the
    proposals' extension rule, and a priority at a nonzero offset.
  - Reported in `normalized`: a branch byte other than 0 or 1.
- **Other custom sections** (producers, `sourceMappingURL`, unknown names) are kept
  verbatim in `extras` with their offset and position, and reported in `outside`.
  None is dropped silently.
- **Placement.** The writer puts `name` last, `target_features` after the last
  non-custom section, and the hint sections just before code, in its order. A
  metadata section anywhere else is reported as `normalized placement`.
- **Other normalizations reported:**
  - empty sections;
  - local declarations not in maximal runs;
  - a `0x7F` import group with a shared description, which the writer writes as `0x7E`;
  - element-segment flags other than the writer's choice;
  - data flag 2 on memory 0.

  Inside instructions and types, normalizations are not reported: non-minimal LEB128
  and the long forms are listed in the instruction decoder's normalization section
  above.
- **Outside the target syntax.** Legacy `delegate` and `rethrow` are the errors
  `delegate` and `outsideTarget "rethrow"`, as upstream rejects both. An empty compact
  import group is dropped and reported.
- **Implementation limit.** At most `maxLocals` (50 000) locals per function, the same
  limit as the Core decoder. Above that the error is `tooManyLocals`, where upstream
  allows up to 2³²−1.

### Encoding choices

The decoder fills `Encoding.importGroups` so that the writer reproduces the input's
groups:

- a `0x7F` group of `n` imports becomes `byModule n`;
- a `0x7E` group of two or more becomes `byModule n` (the writer turns a shared-description
  `byModule` back into `0x7E`);
- a `0x7E` group of one becomes `byModuleAndDesc 1`.

`labelNames` is left at `true`.

### Proved: the section-layer readback law (`Decode.Sections.Thms`)

- `uleb?_uleb`: the bounded reader inverts `uleb`.
- `splitSections_frames`: concatenated frames split back into exactly their ids and
  payloads.
- `sect_ok`: a successful `sect id c` appends `frame (id, bytes of c)`.
- `splitModule_write`: a module written as the header followed by `sect`s, which is
  how `Binary.output` writes every section, splits back into exactly the ids and
  contents its section encoders produced. Custom sections are included.

The payload layer is checked rather than proved, by the tests below.

### Checked

- **Golden module.** The writer's golden module is the reference compiler's bytes for
  `tests/wax-full/encode/module.wat`. It decodes with:
  - metadata equal to the fixture's: names, hints at ordinals 4, 15 and 20, and the
    compilation priority;
  - encoding equal to the fixture's: import groups;
  - bodies that are hint-free;
  - no flags.

  It re-encodes byte for byte, and its exact layout is pinned.
- **Mutations.** Single-section changes of the golden module check every policy above,
  with exact module offsets:
  - a hint inside `br_if`'s immediate, at module offset 342 + 13;
  - a hint section after code, at 382;
  - a misplaced tag section, at 114;
  - a trailing byte in the memory section, at 119;
  - a truncated `name` section;
  - an unknown custom section kept at offset 8;
  - a `name` section moved first, which reads the same names;
  - `target_features` twice, and in its canonical place;
  - import groups.
- **Independent corpus (#7729).** The corpus has 118 modules: its 20 byte-written
  binaries, checked against their recorded SHA-256, and its 98 `.wat` cases compiled
  with the pinned wasm-tools 1.262.0 (`tests/wax-full/decode/module_corpus.py`).
  - 8 are rejected with the exact pinned error and offset: 6 malformed binaries, plus
    `delegate` and `rethrow`.
  - The 2 well-formed but invalid modules decode.
  - All 110 decodable modules reach a writer fixpoint.
  - 94 come back byte for byte. The other 16 are pinned with their flags:
    - unknown, producers and `sourceMappingURL` sections, kept in `extras`;
    - `name` placed first;
    - empty sections;
    - split local runs;
    - an element flag choice;
    - an absent data count;
    - the four `padded_*` cases, whose non-minimal LEB128 is normalized without a flag.

## Integration prerequisites

1. **T1 (#7691) must merge first,** then #7704 (module shape) and #7724 (instruction
   decoder). The module decoder is stacked on all three. It imports only their public
   headers: `Target.*`,
   `Binary.Encode.Defs` and `Binary.Leb.Defs`. If T1 renames constructors or opcode
   table functions, `Decode.Ops` follows.
2. **T2 module shape (#7704).** The module decoder targets `Target.Output` as #7704
   publishes it, along with `Target.detachHints` and `Module.numFuncImports`. It also
   uses the writer's `funcIndices?` to report element-flag normalization. If #7704
   changes the `Output` record, `Decode.Module` follows.
3. **Name section.** It is parsed by `Binary.Names.readNameData` (#7707), which is on
   `main`; this decoder only maps its result into `Target.Names`.
4. **LEB128 readback proof.** `readU`/`readS` use the algorithm of
   `Binary.Core.Decode.readU`/`readS`, whose soundness against the `UN`/`SN` grammar is
   proved in `Binary/Core/Decode/Leb.lean`. The generic law that they read back the
   writer's `uleb n`/`sleb i` belongs to the LEB proof lane and is not duplicated here.
   With that law, the opcode-table theorems above extend to per-instruction readback
   theorems.
