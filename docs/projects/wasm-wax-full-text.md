# Wax full lowering: text layer (tracks T3 and T4)

This is the text side of the full Wax 0.3.0 lowering described in
[wasm-wax-full-lowering.md](wasm-wax-full-lowering.md). The reference is
[ocsigen/wax](https://github.com/ocsigen/wax) at commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` (release `v0.3.0`), introduced in
[Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/).

It works on the published contracts and defines no data types of its own:
- the text-instance spelling and module, `Target.Text.Defs` and `Target.TextModule.Defs`
  (`Spelling.text`, `TIdx`, `TTypeUse`, `TConst`, `TV128`, `Text.Module`);
- the target shape, `Target.Module.Defs` (`Output`: payload, metadata and encoding);
- the writer, `Binary.Module.Defs`, and the hint join, `Target.Join.Defs`.

It provides two things:
- **T3**, a resolver from `Text.Module` to `Output`;
- **T4**, a WAT printer for `Text.Module`, with two output modes.

## Modules

| Module | Contents | Upstream |
| --- | --- | --- |
| `Text.Escape.{Defs,Thms}` | String-literal escaping (readable UTF-8, or every byte as `\hh` for non-text bytes), `idchar`, the `$id` / `$"…"` spelling, and readers for both | `unicode.ml` `escape_string`, `lexer.ml`, `output.ml` `id_string` |
| `Text.Resolve.Defs` | Instruction-level resolution: names, labels, fields, aliases, block-type normalization, type uses with implicit types, literals, `TInstr → BInstr` | `text_to_binary.ml` `instr`, `parser.mly` `block_type` |
| `Text.Resolve.Module.Defs` | `module_ : Options → Text.Module → Except String Output` | `text_to_binary.ml` `module_` |
| `Text.DeclareRefs.Defs` | Declares the functions that bodies reference with `ref.func` | `declare_refs.ml` |
| `Text.Aliases.Defs` | Expands value-type aliases and drops their definitions | `Ast_utils.expand_type_aliases` |
| `Wat.Mnemonic.{Defs,Thms}` | Mnemonic and natural-alignment tables. Each is defined exactly where T1's encoder has an opcode. | `output.ml`, `simd.ml` |
| `Wat.Render.Defs` | Types, type uses, limits, hints, and flat instruction lines with upstream's 78-column line filling | `output.ml`, `printer.ml` |
| `Wat.Module.Defs` | `renderModule : Mode → Text.Module → Except String String` | `output.ml` `modulefield`, `prepare` |
| `Wat.Tests`, `Wat.ModuleTests` | Golden tests, described below | — |

## Output modes

- **`Mode.wax`** prints what `wax -i wat -f wat --unfold` prints, Wax extensions included:
  `(@type $a)` alias uses and definitions, `(@feature …)`, `(@string …)` and `(@if …)`.
- **`Mode.plain`** prints standard WAT, with no Wax-only syntax. It prints what
  `wax --unfold --desugar` prints:
  - aliases are expanded;
  - functions referenced only from bodies are declared, which strict reference validation
    requires;
  - `(@feature …)` is dropped. It affects only the `target_features` custom section.
  - `(@string …)` and `(@if …)` are rejected, because plain WAT cannot express them
    unresolved.

  The `(@metadata.code.…)` hint annotations are kept: they are the hinting proposals' own
  text format.

Both modes keep type uses as written: an explicit `(type $t)` stays, and so does an inline
signature. Both modes also keep hints on their instructions.

The layout is flat: one instruction per line. The flat layout is lossless; the folded layout
of `folding.ml` is not reproduced. Fields are laid out as upstream lays them out, including
upstream's breaks of long type definitions and recursion groups.

## Resolution (T3)

`module_` follows upstream's `module_` field for field.
- **Pass 1.** It builds every index space in field order, with imports expanded from their
  compact groups, and the struct field names and alias definitions.
- **Pass 2.** It then fills the target shape:
  - **Payload.** Bodies carry no hints. Names inside types are erased.
  - **Implicit types.** These are appended after the explicit types as singleton final
    groups, in upstream's order: imports, function declarations, function bodies, table
    initializers, globals, element segments, data segments, then tags. This is not the
    text format's textual order (see below).
  - **Inline definitions.** Inline table segments and inline memory data become active
    segments, in field order. Inline exports are placed in field order.
  - **Metadata.** Hints are keyed by instruction ordinal (`Target.detachHints`). It also
    holds each function's compilation priority and the `name` maps: module, functions,
    locals with parameters, labels in pre-order, types, fields, tags, globals, tables,
    memories, data and elements. Each distinct `(@feature …)` becomes one `+name`
    `target_features` entry.
  - **Encoding.** Compact import groups become `ImportGroup`s when
    `Options.compactImports` is set (`-X compact-import-section`).
- **`Declare_refs`.** By default, upstream's `Declare_refs` pass runs first, as `wax` does
  for WAT input.

Constants are read through the repository's literal readers
`Tools.Wast.Json.{intLit?, natLit?, floatLitFast?}`. These are sound for the spec's
`Text.IN`, `Text.UN` and `Text.FN`.

Compared with upstream, resolution is stricter in two places:
- a name bound twice in one space is an error;
- an inline signature after `(type x)` must match type `x`.

It is also more lenient in one: a type use with neither part is the empty signature.
Unknown names, cyclic or unknown aliases, unreadable literals, `(@string …)` globals and
`(@if …)` fields are errors.

## Evidence: what is proved, what is tested, what is neither

1. **Compiler output (golden tests, not proofs).**
   - `Wat.ModuleTests` holds three whole modules as `Text.Module` values:
     `tests/wax-full/text/text.wat`, and T1's and T2's `tests/wax-full/encode/families.wat`
     and `module.wat`.
   - Its `#guard`s check, for each module:
     - the wax-mode and plain-mode renderings, against the expected texts embedded in that
       file;
     - the bytes of `Binary.outputBytes (module_ opts m)`, against the expected hex.
   - `tests/wax-full/text/modules.py` checks those embedded expectations against `wax`
     v0.3.0:
     - the wax-mode rendering equals `--unfold`, and the plain-mode rendering equals
       `--unfold --desugar`, both byte for byte once comment and blank lines are dropped;
     - the bytes equal the reference binary: payload, names, hints, `target_features` and
       import groups, including `Declare_refs`'s added segment in `families`.
   - `Wat.Tests` checks the instruction lines and the function bytes of each function on
     their own.
2. **Text image (proved).** In `Text.Escape.Thms`:
   - `readStringBody_escapeChars`: a rendered string reads back as its bytes, in both the
     readable and the binary mode, and stops at its closing quote;
   - `readId_idSpelling`: a rendered `$id` reads back as the identifier and stops at the
     end of the token.
3. **Reader soundness (independent read-back, not proved).** `modules.py` has
   `wasm-tools` 1.262.0 `parse` each plain rendering, then validates the result with an
   explicit feature list. It compares the module, printed without custom sections and
   with compact groups expanded, against the reference binary's. It also reports each
   custom section as `same`, `differs` or `absent`. It also has `wax` read each wax-mode
   rendering back, which gives the expected bytes.

   Results:
   - The payload is the same for `text` and `module`.
   - For `families`, it is the same once implicit types are numbered by first use.
     `wasm-tools` appends implicit types in textual order and upstream in its own order,
     so the block type of `$switching` gets a different index.
   - `branch_hint` and `name` sections are the same, except for one known `wasm-tools`
     defect. With a compact import group, `wasm-tools` keys `module`'s branch hint to
     function 1 instead of 2.
   - `instr_freq`, `call_targets`, `compilation_priority` and `target_features` are not
     produced by `wasm-tools`.

```sh
# wax-linux-x86_64 of ocsigen/wax v0.3.0 (SHA-256 b30db250acb3f50f38e46177120fe43de22a296fd263f8cef61681987dd7c9ed,
# as in the release's SHA256SUMS); wasm-tools 1.262.0 x86_64-linux.
python3 -I tests/wax-full/text/modules.py WAX WASM_TOOLS Silmaril/Wasm/Wax/Full/Compile/Wat/ModuleTests.lean
python3 -I tests/wax-full/text/golden.py WAX WASM_TOOLS tests/wax-full/text/text.wat FEATURES   # per function
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Wat.ModuleTests Silmaril.Wasm.Wax.Full.Compile.Wat.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Thms Silmaril.Wasm.Wax.Full.Compile.Wat.Mnemonic.Thms
```

## Notes for the other tracks

- **T8 (lowering).**
  - Producing the published `Text.Module` is enough: `module_` and `renderModule` take it
    as it is.
  - An absent function type use may be `(none, none)` or `(none, some ⟨#[], #[]⟩)`.
  - Single-instruction offsets print folded and items print as `(item …)`, as upstream
    prints them after `--unfold`.
- **T2 (shape).** The resolver fills every `Output` field. It needs no change to the
  published types.
- **T9 (differential harness).** `modules.py` is the per-module check, and the harness can
  reuse its `renumber_implicit` and `expand_imports` normalizations.

## Not done

- the folded layout;
- `@string` desugaring (upstream's string-type interning) and `@if` specialization;
- a WAT reader in Lean: the read-back check above uses external readers;
- agreement with the certified `Tools.Print.printModule` on the Core 3.0 + SIMD subset
  (T7).
