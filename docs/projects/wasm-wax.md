# Wax

[Wax](https://ocsigen.org/wax/) is a Rust-like syntax for WebAssembly by Jérôme Vouillon,
announced in [Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/)
(Tarides, 26 November 2026). The announcement links the implementation,
[ocsigen/wax](https://github.com/ocsigen/wax) (Apache-2.0), and its
[documentation](https://ocsigen.org/wax/). This development formalizes a fragment of
Wax in Lean, as executable code, and connects it to the repository's Core 3.0 binary
and text formats.

## Sources and pins

| Source | Pin |
| --- | --- |
| Announcement | <https://tarides.com/blog/2026-11-26-wax/> ("Wax is still young, at release 0.3") |
| Reference implementation | [ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/v0.3.0), commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047` |
| Grammar | `src/lib-wax/lexer.ml`, `src/lib-wax/parser.mly`, `src/lib-wax/ast.mli` at that commit |
| Lowering | `src/lib-wax/ast_utils.ml` (`lower_while`), `src/lib-conversion/to_wasm.ml` |
| Language guide | `docs/src/language.md`, `docs/src/correspondence/*.md` at that commit (published at <https://ocsigen.org/wax/>) |
| Reference binary | release asset `wax-linux-x86_64` of `v0.3.0`, checked against the release's `SHA256SUMS` |
| Independent tool | [`wasm-tools`](https://github.com/bytecodealliance/wasm-tools) (validation, text-to-binary) |

## What is formalized

| Layer | Module | Contents |
| --- | --- | --- |
| AST | `Silmaril.Wasm.Wax.Syntax.Defs` | `ast.mli`'s `instr_desc` and `modulefield` restricted to the fragment below, same constructor names |
| Lexer | `Silmaril.Wasm.Wax.Lex.Defs` | `lexer.ml` as longest match with sedlex tie-breaking; strict UTF-8 byte decoding (`decodeUtf8`) |
| Parser | `Silmaril.Wasm.Wax.Parse.Defs` | `parser.mly` as precedence climbing with its `%left/%right/%nonassoc` table; `parseString`, `parseBytes` |
| Lowering | `Silmaril.Wasm.Wax.Elab.Defs` | type-directed elaboration to `Silmaril.Wasm.Module` (`lower`) |
| Outputs | `Silmaril.Wasm.Wax.Compile.Defs` | `toWasm` (certified encoder `Binaryen.Exe.encodeModule?`), `toWat` (`Tools.Print.printModule`, read back by the certified text parser), and their compositions with both parsers |
| Driver | `tools/wax/WaxLean.lean` | `wax-lean INPUT.wax [-f wasm\|wat\|ast] [-o OUTPUT]` |
| Tests | `Silmaril.Wasm.Wax.Tests`, `tests/wax/` | golden binaries from the reference compiler; accepted and rejected inputs; differential script |

### Coverage map (against `ast.mli` of `v0.3.0`)

| Upstream construct | Status |
| --- | --- |
| Literals: integers (decimal, hex, `_`), floats (decimal, hex, `inf`, `nan`, `nan:0x…`), characters with all escapes | parsed and lowered; flexible literal typing as in the language guide |
| Strings `"…"`, `t # "…"` | parsed (bytes, `\xNN` may be non-UTF-8); lowering only as export/import names |
| Unary `- + !`, all binary operators, compound assignment, `?:` | parsed and lowered |
| `let` (single, annotated, multi-value, `_`), `=`, `:=`, `_ = e` | parsed and lowered |
| `as` (numeric conversions, `_s`/`_u`/`_strict`, reference casts, `&i31` boxing, `i31`/packed reads), `is`, `!` (non-null), `(e : t)` | parsed and lowered |
| Struct and array types, literals (`{t\| …}`, `{..}`, `[t\| …]`, `[v; n]`, `[..; n]`), field and element access, `.length()` | parsed and lowered |
| Numeric methods (`abs`, `sqrt`, `clz`, `rotl`, `min`, `to_bits`, …) | lowered |
| `do`, `loop`, `if`/`else`, `while` (with continue-expression), labels, `br`, `br_if`, `br_table`, `br_on_null`, `br_on_non_null`, `br_on_cast(_fail)`, `return`, `become`, `nop`, `unreachable` | parsed and lowered (no block parameters or multi-value block types) |
| Functions, globals (`const`/`let`), imports (functions, globals; grouped and single), `#[export]`, `#[export = "…"]`, `#[import = "…"]`, `#[start]`, type aliases, `rec` groups, supertypes, `open` | parsed and lowered |
| Holes `_`, `Sequence` as an operand, calls through references (`call_ref`) | parsed; not lowered |
| Memories, data, tables, element segments, tags, exceptions (`try`, `throw`), stack switching, SIMD, wide arithmetic `i64::…`, atomics | rejected as unsupported |
| `dispatch`, `match`, descriptors, exact types `&!t`, branch and compilation hints, conditional compilation, `#![module]`/`#![feature]` | rejected as unsupported |
| Non-ASCII identifiers (`XID_Start`/`XID_Continue`) | rejected (documented divergence) |
| Comments and layout (trivia), source maps, formatter, lints, LSP | not modelled |
| Decompilation (Wasm/WAT to Wax) | not implemented |

The lowering reproduces the reference compiler's index assignment, type reuse and
instruction selection on this fragment (see the module documentation of
`Silmaril.Wasm.Wax.Elab.Defs`). It is not a complete type checker: inputs that the
reference rejects for typing reasons outside the checks listed there may be lowered to
modules that fail Wasm validation.

## Checks

```sh
lake build Silmaril.Wasm.Wax.Tests wax-lean
python3 -I tests/wax/differential.py .lake/build/bin/wax-lean path/to/wax-linux-x86_64 path/to/wasm-tools
```

The differential script compares, for every `tests/wax/valid/*.wax`, the `wax-lean`
binary with the reference binary minus its custom sections (byte for byte), validates
it with `wasm-tools validate`, and re-assembles the `wax-lean` WAT with `wasm-tools parse`
(byte for byte); every `tests/wax/invalid/*.wax` must be rejected by both compilers.
