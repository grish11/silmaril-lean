# Wax decompiler: names

This part of the [Wax decompiler](https://github.com/hiloopai/silmaril-lean/pull/7689)
reads the names a Wasm binary carries and turns them into Wax identifiers. It lives under
`Silmaril.Wasm.Wax.Full.Decompile.Names` and has two stages:

| Stage | Module | State |
| --- | --- | --- |
| `name` custom section reader | `Names.Section` (`Defs`, `Thms`, `Tests`) | this change |
| Identifier selection and freshening | `Names.Alloc` | next |

The reader is Wasm-generic. Names are optional metadata next to the decoded module: the
verified Core decoder (`Binary.Core.decode?`), validation and `Decompile.Input` are not
changed, a broken `name` section never makes a module fail, and module equality never
depends on names. Exact source-name preservation is not claimed: a name that is not a
usable Wax identifier, or that clashes, is replaced or suffixed (see the allocation stage).

References: the WebAssembly Core 3.0
[name section](https://webassembly.github.io/spec/core/appendix/custom.html#name-section),
and ocsigen/wax `v0.3.0` (commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):
`src/lib-wasm/wasm_parser.ml` (`parse_name_subsections`, `name_map`),
`src/lib-conversion/namespace.ml` and `src/lib-conversion/from_wasm.ml` (`Sequence`,
`LabelStack`, `sanitize_identifier`).

## Reader

```lean
namespace Silmaril.Wasm.Wax.Full.Decompile.Names
def readNameData : ByteArray → Except String Report        -- one name-section payload
def readModuleNames : ByteArray → Except String ModuleNames -- a whole module's bytes
def Report.names : Report → NameSection
def ModuleNames.names : ModuleNames → NameSection             -- `{}` when there are none
def NameMap.get? : NameMap → Nat → Option String
def IndirectNameMap.get : IndirectNameMap → Nat → NameMap
```

`NameSection` has one field per index space: `module`, `funcs`, `locals` (indirect, by
function), `labels` (indirect), `types`, `tables`, `memories`, `globals`, `elems`, `datas`,
`fields` (indirect, by type) and `tags`.

### Acceptance

The subsection ids read are Core 3.0's 0, 1, 2, 4, 10 and 11, and the extended convention's
3 (labels) and 5–9 (tables, memories, globals, element and data segments), with upstream's
shapes. `readNameData` fails only when the subsection framing is broken: a truncated id or
size, a size past the end of the payload, or a size LEB128 longer than five bytes. Otherwise
each framed subsection is kept or skipped with an `Issue`:

| Subsection | Outcome | Upstream Wax 0.3.0 |
| --- | --- | --- |
| id above 11 | skipped, `unknownId` | skipped |
| id not above an id already seen (repeat or out of order) | skipped, `outOfOrder`; the first wins | accepted; the last wins |
| contents not exactly of the id's shape: bad LEB128, a count past the end, invalid UTF-8, indices not strictly increasing, bytes left over | skipped, `malformed`; the id still counts as seen | the whole module is rejected (bytes left over are ignored) |
| empty name | kept | dropped |

A malformed subsection's id still counts as seen, so one subsection's bytes decide each index
space. Indices are not checked against the module, because the spec does not require them
to be in range. `Report.conformance` is `standard` (only Core 3.0 ids, no issues),
`extended` (no issues) or `partial_`.

`readModuleNames` checks the header and the section framing (it fails exactly where that
framing is broken, which `decode?` also rejects) and reads the first custom section named
`name`. A later `name` section is ignored (`extraNameSection`). A `name` section followed by
a non-custom section is still read (`notLast`), since the spec only says it *should* come
last. If its subsection framing is broken, there are no names (`malformedNameSection`).

### Guarantees (`Names/Section/Thms.lean`)

- `readNameData_good`: every kept subsection is a well-formed `Subsection` of its id's
  shape, and the kept ids strictly increase. So each name map has distinct, increasing
  indices, and each index space comes from at most one subsection.
- `readNameData_clean`: with no issues, the payload is exactly `NameData` of the kept
  subsections. That is the spec grammar, transcribed in `Defs.lean` on top of the
  repository's `U32`, `Vec` and `Name` productions.
- `readNameData_standard`: a `standard` report is a `StandardNameData`.

These are soundness results, reusing the Core decoder's `readU`, `readName` and `readVec`
together with their soundness lemmas. Completeness and the section walk of
`readModuleNames` are covered by fixtures (`Tests.lean`: 48 checks, positive and negative,
including ones confirming that `decode?` still accepts modules with broken `name`
sections).

## Allocation (next)

Planned interface, for the main decompilation lane to review. It is policy-parametric
because `Identifier.isValid` arrives with the full syntax layer
([#7688](https://github.com/hiloopai/silmaril-lean/pull/7688)):

- A namespace has a kind with upstream's reserved words: `regular` (Wax keywords),
  `type` (keywords and built-in type names) or `label` (none). As upstream, functions,
  globals, memories, tables, data and element segments share one namespace, while types,
  tags, each function's locals and each struct's fields get their own. Locals also avoid
  the module names the body references, and a label avoids every enclosing label.
- Candidates are, in order: the `name` section entry, made usable as upstream's
  `sanitize_identifier` does; then an export name; then a deterministic default (`f`, `g`,
  `t`, `x`, `l`, …). A candidate is used if it is a valid Wax identifier (Unicode XID per
  the full syntax contract), is not reserved, and is not taken. Otherwise the least free
  `c_n` is used.
- Planned theorems: every output is a valid identifier, not reserved, not avoided; outputs
  within a namespace are pairwise distinct; the index ↦ name map has a left inverse
  (index recoverability); and a usable, first-claimed source name is kept exactly.

## Checks

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Decompile.Names.Section.Thms \
  Silmaril.Wasm.Wax.Full.Decompile.Names.Section.Tests
```
