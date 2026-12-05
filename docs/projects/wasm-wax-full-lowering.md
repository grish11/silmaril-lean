# Wax full lowering: target integration

This track lowers the whole of [Wax](https://ocsigen.org/wax/) 0.3.0 to WebAssembly binary and
text. Wax was announced in
[Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/)
(Tarides, 26 November 2026). The reference implementation is
[ocsigen/wax](https://github.com/ocsigen/wax), pinned at commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release `v0.3.0`, Apache-2.0).

The modules live under `Silmaril/Wasm/Wax/Full/{Elab,Compile}/`. The full surface grammar
(`Full/{Syntax,Lex,Parse}`) is a separate track. The named fragment in
`Silmaril/Wasm/Wax/{Syntax,Lex,Parse,Elab,Compile}` (pull request #7679) is also separate.
This track neither edits nor imports either of them.

## Upstream pipeline

Upstream compiles Wax in three steps. Its OCaml source paths are the reference for each Lean
module:

1. `src/lib-wax/typing.ml` type-checks and elaborates the Wax AST.
2. `src/lib-conversion/to_wasm.ml` lowers it to the **text** instance of the Wasm AST
   (`src/lib-wasm/ast.mli`, module `Text`), which has symbolic indices.
3. That AST is emitted in two ways:
   - as WAT, by `src/lib-wasm/output.ml`;
   - as a binary, through `src/lib-wasm/text_to_binary.ml`, which resolves names and expands
     aliases into the **binary** instance (`Binary`), then `src/lib-wasm/wasm_output.ml`.

Both emitted formats are therefore produced by Lean code, as upstream does. Neither is
produced by calling an external tool.

## Implemented

| Module | Contents | Upstream |
| --- | --- | --- |
| `Full.Compile.Target.Types.Defs` | Type family, parametric in the index and alias type. Covers `cont`/`nocont`, `exact`, `descriptor`/`describes`, shared and custom-page-size limits, memory64. | `ast.mli` `Make_types`, `limits` |
| `Full.Compile.Target.Instr.Defs` | The instruction syntax, parametric in a `Spelling` (functor argument `X`); `Spelling.binary` is `Ast.Binary`. All operator families. | `ast.mli` `Make_instructions` |
| `Full.Compile.Target.Atomics.{Defs,Thms}` | The threads opcode table and mnemonics. Proved: 66 entries, opcodes and operations each pairwise distinct, `ofOpcode?`/`opcode?` inverse on the table, distinct mnemonics. | `atomics.ml` |
| `Full.Compile.Binary.Leb.{Defs,Thms}` | LEB128 writers with `u32`/`u64`/`sN` range checks. Proved: `ulebValue (uleb n) = n`, `slebValue (sleb i) = i`. | `wasm_output.ml` `Encoder.uint`/`sint` |
| `Full.Compile.Binary.Encode.Defs` | Type and instruction encoder. It collects hints with their opcode offsets. | `wasm_output.ml` `Encoder` |
| `Full.Compile.Target.Module.Defs` | The binary module. Covers import groups (compact import section), exact function imports, element and data modes, code with compilation priority, the extended `name` maps, and `target_features`. | `ast.mli` `Binary` |
| `Full.Compile.Binary.Module.Defs` | Module writer. Covers: section order and the data count; `shared_type_groups`; the element-segment flag choice; local coalescing; the four `metadata.code.*` sections with body-relative offsets; `target_features`; the `name` section (sorted, duplicate indices rejected). | `wasm_output.ml` `module_`, `hints.ml` payloads |
| `Full.Compile.Binary.Tests` | Golden function bodies from the reference compiler for nine feature families, plus twelve rejected encodings. | — |
| `Full.Compile.Binary.ModuleTests` | The whole binary of `module.wat`, byte for byte against the reference compiler. | — |

### Deliberate differences from upstream

- **Errors instead of crashes or clamping.** Upstream sometimes crashes (`assert false`,
  `failwith`) or silently writes a malformed value (a non-power-of-two `align` becomes 0). In
  those cases the encoder returns an error instead. This covers:
  - instructions that are representable but do not exist;
  - out-of-range lane indices;
  - indices or offsets that do not fit their wire field;
  - `v128` immediates that are not 16 bytes.
- **Hints are a wrapper node.** Upstream stores hints in a record field; here they are a
  `hinted` wrapper node. The recorded offset is the same.
- **Immediates use text order.** `memoryInit` and `tableInit` keep their immediates in text
  order in both instances. Upstream's binary instance swaps them; here the encoder writes the
  wire order.
- **Indices use the signed writer, as upstream does.** Upstream writes some indices with its
  signed writer: function types, export and start indices, tag and import type indices. The
  writer here does the same, which keeps byte equality with the reference. For an index in
  `[64, 128)` this gives a valid two-byte `u32`.
- **Not modelled.** Source maps, and the `coalesce_imports` path for binary input, which Wax
  compilation does not use.

### Evidence

`tests/wax-full/encode/golden.py` reproduces the golden bytes:

```sh
python3 -I tests/wax-full/encode/golden.py path/to/wax-linux-x86_64 path/to/wasm-tools \
  tests/wax-full/encode/families.wat
python3 -I tests/wax-full/encode/golden.py path/to/wax-linux-x86_64 path/to/wasm-tools \
  tests/wax-full/encode/module.wat --module
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Binary.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Binary.ModuleTests \
  Silmaril.Wasm.Wax.Full.Compile.Binary.Leb.Thms Silmaril.Wasm.Wax.Full.Compile.Target.Atomics.Thms
```

What the script does:

1. Compiles `families.wat` with the `v0.3.0` release binary `wax-linux-x86_64`, using
   `-X custom-descriptors --validate`. The binary's SHA-256 is checked against the release's
   `SHA256SUMS`.
   With `--module`, it also passes `-X compact-import-section`.
2. Validates the result with `wasm-tools validate --features all` (1.264.0; older releases
   reject the compact import section).
3. Prints each function body, or with `--module` the whole binary.

Branch-hint offsets in the binary count from the start of the function body, including the
locals vector. The tests check that convention.

## Target module shape (T2, shared contract)

All four tracks use the same target IR:
- lowering (Wax → target);
- extension validation (T5);
- the extended-target byte reader;
- decompilation (bytes → Wax).

`Target.Output` has three separate parts:

| Part | Type | Contents | Affects validation or execution |
| --- | --- | --- | --- |
| Semantic payload | `Target.Module` | The type section with its recursion groups. Imports as a flat list, in index order. Every index space and segment. Code as locals plus a **hint-free** body. | yes |
| Metadata | `Target.Metadata` | The `name` maps; `target_features` entries; per defined function, hints keyed by **instruction ordinal** (pre-order position, `Target.Walk`) and the compilation priority | no |
| Encoding | `Target.Encoding` | The grouping of the import list under the compact-import-section proposal; whether label names are written | no; it changes bytes only |

Upstream (`Ast.Binary`) mixes the three:
- import groups are entries of the import list;
- hints sit on instruction records, keyed by byte offset in the binary;
- names sit in annotated type arrays.

Here, ordinals stand in for byte offsets, and `Target.Join` (`attachHints`/`detachHints`)
converts between metadata hints and instruction-level `hinted` nodes. The writer rejects a
payload that contains `hinted` nodes, a hint whose ordinal is past the end of its body, and
an import group whose imports do not share their module (or description).

**Feature flags.** `Target.Proposals` computes, from the payload alone, which post-3.0
proposals a module uses: threads, stack switching, wide arithmetic, custom descriptors,
custom page sizes, legacy exceptions. A module with none is in the Core 3.0 + SIMD subset
that the certified stack can carry (T7). The language options of the reference compiler
(`-X`) are the AST track's `Full.Options.Feature`. Of those:
- `custom-descriptors` maps to `TargetCheck.proposals`;
- `compact-import-section` maps to `Encoding.importGroups`.

| Module | Interface |
| --- | --- |
| `Full.Compile.Target.{Types,Instr}.Defs` | Target types and instructions. The binary instance is `Spelling.binary`; the text instance is `Spelling.text` (`Target.Text.Defs`). |
| `Full.Compile.Target.Module.Defs` | `Module`, `Metadata`, `Encoding`, `Output` |
| `Full.Compile.Target.TextModule.Defs` | The text-instance module (`Ast.Text.modulefield`). T8 produces it, T3 resolves it to `Output`, and T4 prints it. Hints stay on instructions there, as WAT annotations do. |
| `Full.Compile.Target.Walk.Defs` | `preorderList`: instruction ordinals |
| `Full.Compile.Target.Join.Defs` | `attachHints`, `detachHints` |
| `Full.Compile.Target.Proposals.Defs` | `Proposal`, `Module.proposals` |
| `Full.Compile.Target.Layout.{Defs,Thms}` | Index spaces: `typeList`/`type?`/`funcType?`, `funcTypes`/`tableTypes`/`memoryTypes`/`globalTypes`/`tagTypes`, `importCount`, `numFuncImports`, `spaceSize`, `localTypes`, `indicesInRange`. Proved: defined functions follow the imported ones (`funcTypes_drop`). |
| `Full.Compile.Target.Normalize.{Defs,Thms}` | The **metadata-erased view**, which is opt-in. `Module.eraseMetadata` drops names stored inside types and `hinted` nodes. `Output.eraseMetadata` also drops all metadata and encoding choices. Proved: imports, exports, the function index space, and the type and body counts are kept. |
| `Full.Compile.Binary.Module.Defs` | `outputBytes : Output → Except String ByteArray`, and `moduleBytes` (the payload alone) |
| `Full.Compile.Emit.{Defs,Thms}` | `emit checks o` runs the supplied `TargetCheck`s on the payload, then writes the binary. `emit_ok` proves that a success passed every supplied check and that its bytes are `outputBytes o`. The available checks are `structural` (indices in range, one body per function) and `proposals allowed`. Neither is validation, so `emit []` or `emit [.structural]` guarantees no validity. T5 and T7 plug in as further checks. `erasedBytes` writes the metadata-erased view. |

Evidence (`Binary.ModuleTests`):
- The fixture, written in this shape with three ordinal-keyed hints and two import groups,
  is byte-identical to the reference compiler's binary.
- The bytes of its metadata-erased view contain no custom section and pass
  `wasm-tools validate --features all`. Their printed form equals the reference binary
  after `wasm-tools strip -a`, except that imports are ungrouped.
- Structural comparison is lossless. Dropping one branch hint, or the compilation
  priority, changes the binary.
- Moving hints from metadata onto instructions and back loses nothing.
- `proposals` of the fixture is `[threads, customDescriptors, customPageSizes]`.
- The writer rejects each of the malformed outputs listed above.

## Round-trip relations

Three relations are kept separate:

1. **Structural equality** is equality of `Target.Output`. It is lossless: payload,
   metadata (names, `target_features`, branch and compilation hints) and encoding choices
   all count. It is the default for round trips. Representable hints must survive.
   Decompilation must not drop them, and the writer emits them, checked against the
   reference compiler for all four hint sections.
2. **The metadata-erased view** (`Output.eraseMetadata`, `erasedBytes`) is an explicit,
   opt-in projection.
3. **Parity with upstream's translation** is the table below. Upstream's export, element,
   local, call and cast rewrites are **not** absorbed into either relation. The plan is
   to reproduce modules exactly in our decompiler, using the lowering's policies.
   Where that is impossible, each rewrite gets its own law, guarded by the domain where
   it holds. Examples: a local permutation with its renaming, or `call_indirect` versus
   `table.get` + `call_ref` on a table whose element type matches the call type.

## Round-trip normalization (measured upstream behaviour)

`tests/wax-full/roundtrip/normalize.sh` measures what a Wasm → Wax → Wasm round trip
through the reference compiler changes. It runs on both fixtures, and both recompiled
binaries validate. The script prints the full diff, and the diff after
`wasm-tools strip -a`, which removes all custom sections.

| Change | Class | Fixture |
| --- | --- | --- |
| Names synthesized for unnamed types, parameters, fields, elements, data (`$t_2`, `$x`, `$f`, `$e`, `$d`) | metadata (`name`) | both |
| `target_features` section added for the enabled features | metadata | both |
| Hint payload offsets shift with the code; hint values kept | metadata (`metadata.code.*`) | module |
| Imports regrouped (`env` `g` joins the `env` group; the flattened list is unchanged) | encoding (`Encoding.importGroups`) | module |
| Element segment 0 written with expressions and an explicit table (flag `0x06`) instead of the compact index list (`0x00`) | encoding | module |
| Export order changed (`mem` after `f`) | abstract module, observable in the order of exports | module |
| Declarative element segment dropped; later element indices renumbered | abstract module, needs an index remapping | module |
| Locals reordered (`i32 i32 i64` → `i32 i64 i32`, uses renumbered) | abstract module, local permutation | module |
| `table.get t; call_ref $ft` fused into `call_indirect t (type $ft)` | abstract module. Same results; null trap vs uninitialized-element trap | module |
| `ref.cast_desc_eq (ref null $obj)` refined to `(ref null (exact $obj))` (the descriptor operand is exact) | abstract module, more precise static type | families |

The first three rows are metadata, which the erased view drops. The next two are encoding
choices, which `Encoding` records. The rest change the abstract module and are covered by
no relation here.
A round-trip theorem must allow them, as an index or local permutation or a proved
instruction equivalence, or the decompiler must avoid them. Those choices belong to the
decompilation track.

## Text-instance foundation (for T3/T4)

The text spelling is published separately, so that the text resolver (T3) and the WAT
printer (T4) can build on it without duplicating it:

- `Full.Compile.Target.Text.Defs` defines `Spelling.text`, the counterpart of `Ast.Text`.
  Indices are `TIdx`, either a number or a symbolic `$id`. Labels are `Option String`.
  Type uses are `Option TIdx × Option TFuncType`. Aliases are the alias's name. Constants
  are literal text (`TConst`, `TV128`). `TInstr` is the text instance's instruction type.
- `Full.Compile.Target.TextModule.Defs` defines the text module, the counterpart of
  `Ast.Text.modulefield` and `module_`. It has inline exports, typed numeric data runs,
  string globals, `(@feature)`, `(@type)` aliases and `(@if)` fields. Hints stay on the
  instructions as `hinted` nodes, which correspond to the WAT `(@metadata.code.…)`
  annotations.

Each track uses the text module in one direction:

| Track | Use |
| --- | --- |
| T8 lowering | produces it |
| T3 resolver | consumes it and produces `Target.Output` (`Target.Module.Defs` in the T2 shape) |
| T4 printer | prints it |


## Target gap analysis: Silmaril's Wasm stack

The table below covers `Silmaril.Wasm.Module` and its certified tools:

- `Binaryen.Exe.encodeModule?`, with soundness theorem `encodeModule?_sound`;
- `Binary.Core.Decode.decode?`;
- `Validation.Check.validate?`, sound and complete;
- `Tools.Print.printModule`, whose output is checked by read-back.

Legend: ✓ supported, ◐ partial, ✗ absent.

| Family | AST | Certified encoder | Decoder | Text | Validator | Evidence |
| --- | --- | --- | --- | --- | --- | --- |
| GC, typed refs, tail calls, `try_table` | ✓ | ✓ | ✓ | ✓ | ✓ | `Instructions.lean`; `Binaryen/Exe/Encode.lean` `0xFB` cases |
| Legacy `try`/`catch` | ◐ side AST | ✗ | ✓ | render only | ✗ | `Extensions/LegacyExceptions/Types.lean` |
| Block types with parameters (`typeIdx`) | ✓ | ✓ | ✓ | ◐ certified WAT syntax rejects them | ✓ | `Binaryen/Toolkit/WatSyntax.lean` `blockTypeSyntax?` |
| SIMD, relaxed SIMD | ✓ | ✓ | ✓ | ✓ | ✓ | `Ops.lean`, `SIMDEncode.lean`, `Validation/Instr/Vector.lean` |
| Stack switching | ✗ | ✗ | ✗ | ✗ | ✗ | `Types.lean`: `AbsHeapType` has no `cont`, `CompositeType` no `cont` |
| Wide arithmetic | ✗ | ✗ | ✗ | ✗ | ✗ | `Ops.lean`: no `add128`/`mul_wide` |
| Threads (shared memory, atomics) | ◐ side AST | ✗ | ✓ | render only | ✗ | `Extensions/AtomicMemory/Types.lean`, `Extensions/SharedMemory.lean`; `Encode.lean` doc: "Shared memories remain unsupported" |
| Custom descriptors, exact types | ✗ | ✗ | ✗ | ✗ | ✗ | `Types.lean`: `RefType` has no exact flag, `SubType` no descriptor clauses |
| Custom page sizes | ✗ | ✗ | ✗ | ✗ | ✗ | `Types.lean` `Limits`/`MemoryType` |
| Branch hints, compilation hints | ✗ not in `Module` | ◐ `Tools.Layout.branchHintSection` | skipped | ✓ printer | n/a | `Tools/Layout/Defs.lean` |
| Name section (extended subsections) | ✗ not in `Module` | ◐ `Tools.Names` builds it from a WAT tree | skipped | ✓ printer | n/a | `Tools/Names/Defs.lean` |

`Tools.WastEnc` covers every family above, but it is documented as unverified. It encodes from
S-expressions and never builds a `Module`.

So `Silmaril.Wasm.Module` can be the target only for modules in the Core 3.0 + SIMD subset,
without hints or names. Full Wax output therefore goes through the `Full.Compile.Target`
syntax. Agreement with the certified stack is proved on the common subset (track T7 below).

## Work breakdown

The tracks are separable. Each one owns its own modules.

| Track | Scope | Depends on | Upstream |
| --- | --- | --- | --- |
| T1 ✓ | Target syntax, opcode tables, instruction encoder (this change) | — | `ast.mli`, `atomics.ml`, `wasm_output.ml` `Encoder` |
| T2 ✓ | Target module shape (payload, metadata, encoding) and the module writer. Covers: sections 1–13; data count; imports (including compact groups and exact function imports, `0x20`); the `name` section with extended subsections; `metadata.code.{branch_hint,instr_freq,call_targets,compilation_priority}` sections. | T1 | `wasm_output.ml` `module_`, `hints.ml` |
| T3 | Text instance and resolver (`Spelling.text`): name resolution, implicit type uses, alias expansion, desugaring of `String`/`Char` | T1 | `text_to_binary.ml`, `resolve.ml`, `desugar.ml` |
| T4 | WAT printer for the text instance, flat and folded | T3 | `output.ml`, `folding.ml` |
| T5 | Target validator for the families Silmaril cannot validate: stack switching, wide arithmetic, threads, descriptors, page sizes | T1 | `validation.ml` |
| T6 | Elaboration (`Full/Elab`). Subtracks: type and namespace environment; numeric operators and conversions; references and casts; control and labels; memory, SIMD and atomic intrinsics; exceptions and stack switching; module fields and attributes; conditional compilation | grammar track's AST | `typing.ml`, `typing_env.ml`, `simd.ml`, `infer.ml` |
| T7 | Bridge to `Silmaril.Wasm.Module` on the Core 3.0 + SIMD subset, and a theorem that the full encoder agrees with `Binaryen.Exe` there | T1, T2 | — |
| T8 | Lowering from typed Wax to the text instance (`Full/Compile/Lower`) | T3, T6 | `to_wasm.ml` |
| T9 | Differential harness over upstream's test corpus (reference binary and `wasm-tools`) | T2, T4, T8 | `test/` |

## Integration contract with the grammar track

`Full/Elab` consumes the grammar track's AST, a transcription of `src/lib-wax/ast.mli`.
`Full/Compile` produces `Target.Instr` and the module syntax of T2/T3. The modules here
depend on nothing from `Full/{Syntax,Lex,Parse}`.
