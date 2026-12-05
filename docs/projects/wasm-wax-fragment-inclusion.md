# Wax fragment inclusion: the Wax Core Fragment inside full Wax

The **Wax Core Fragment** ([wasm-wax.md](wasm-wax.md), namespace `Silmaril.Wasm.Wax`) is a
named subset of Wax 0.3.0 ([ocsigen/wax](https://github.com/ocsigen/wax) tag `v0.3.0`, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). Full Wax ([wasm-wax-full.md](wasm-wax-full.md),
namespace `Silmaril.Wasm.Wax.Full`) transcribes the whole parsed AST. This project relates
the two ASTs with executable maps and proves how they fit together. Neither development is changed.

| Module | Contents |
| --- | --- |
| `Silmaril.Wasm.Wax.Full.Fragment.Defs` | `embedModule`, `retractModule`, `normModule`, `spliceFree` |
| `Silmaril.Wasm.Wax.Full.Fragment.Thms` | theorems, witnesses, `ParserSound`, `LoweringSound` |
| `Silmaril.Proofs.Wasm.Wax.Full.Fragment` | proofs |

## API

```lean
namespace Silmaril.Wasm.Wax.Full.Fragment
def embedModule (l : Loc) : Wax.Module → Full.Module Loc          -- total inclusion
def retractModule : Full.Module Loc → Option Wax.Module            -- partial retraction
def normModule : Wax.Module → Wax.Module                           -- `do () {…}` ↦ `do {…}`
def spliceFree : Wax.Module → Bool                                 -- no struct field named `..`
-- and per syntax class: embedInstr/retractInstr, embedValType/retractValType, …
```

## Theorems

All theorems hold for every location `l` and every `spliceFree` module.

- `retractModule_embedModule`: `retractModule (embedModule l m) = some (normModule m)`.
- `embedModule_normModule`: `embedModule l (normModule m) = embedModule l m`.
- `embedModule_eq_iff`: two modules have the same image iff they have the same normal form.
  `embedModule_injective_of_norm` is the exact injection on normal forms.
- `normModule_normModule`: the normalization is idempotent.
- The instruction-level versions are `retractInstr_embedInstr` and `embedInstr_normInstr`.

These give `retract ∘ embed = id` on normal forms. A future category of Wax subsets needs
exactly this identity law for its inclusions; no category is defined here.

## How each difference is handled

| Difference | Inclusion | Retraction |
| --- | --- | --- |
| Source locations (`Loc`, `Located`, `Instr.mk` info, `Attribute.span`) | the given `l` everywhere | ignored |
| Hints | `{}` | rejects any hint |
| Attribute guard `#[…, if(c)]` | `none` | rejects a guard |
| `exact` function import | `false` | rejects `true` |
| `descriptor`/`describes` | `none` | rejects either |
| Omitted block type | the empty function type, as upstream `blocktype` does | empty ↦ `none` |
| Block parameter names | unnamed, as upstream `block_param_type` does | rejects names |
| `br_table` default label | appended to the list, as upstream does | last element; rejects `[]` |
| Function label | `(label, body)` pair | split |
| Sugar (`while`, `x op= e`, `{x}` punning, `_ = e`) and value-type aliases | same constructor, not expanded | same constructor |
| Literal spelling (`int`, `float`, string bytes) | kept as written | kept |
| Struct field named `..` | outside the domain (`spliceFree`) | rejects splices |
| Constructors outside the fragment (memories, tables, tags, exceptions, SIMD, stack switching, `match`, `dispatch`, paths, labelled arguments, descriptors, conditional compilation) | not in the image | `none` |

Witnesses in `Thms.lean` check each rejection. One, `embed_block_omitted_eq_empty` with
`block_omitted_ne_empty`, shows the one place where the inclusion is not injective.

## Incompatibility found: explicit `()` block type

The fragment AST distinguishes `do { … }` (`none`) from `do () { … }` (`some ⟨[], []⟩`).
Upstream does not: `parser.mly` line 474 maps an omitted block type to the empty function type,
and `typing.ml` infers results whenever they are empty. The fragment elaborator declares no
results for `()`. As a result, `fn f() -> i32 { do () { 1 } }` is accepted by the `wax` 0.3.0
release binary, with output byte-identical to `do { 1 }`, and rejected by `wax-lean`.
`normModule` is the identification that upstream makes. Lowering statements therefore use
`Wax.lower (normModule m)`. The mismatch is reported on the fragment pull request.

## Parser and lowering commutation

A syntax inclusion does not imply acceptance or meaning. The required agreement is stated
against the full-layer signatures in [wasm-wax-full.md](wasm-wax-full.md). These signatures do
not have implementations yet:

- `ParserSound fullParse`: if `Wax.parseString s = .ok m`, then `fullParse s = .ok y` with
  `retractModule y = some (normModule m)`. The domain is exactly the sources the fragment
  parser accepts. The converse fails: for example, the fragment rejects non-ASCII identifiers.
- `LoweringSound fullLower`: if `retractModule y = some m` and `Wax.lower m = .ok w`, then
  `fullLower y = .ok w`, whatever the locations in `y`.
- `LoweringSound.embed` and `parse_lower_of_sound` show how the two statements compose.

These are definitions, and none of the theorems above assumes them. Once `Full.parseString` and
a full lowering land, the next step is to prove them for those functions.

## Not yet done

- The image is not characterized from the full side: it is not yet proved that
  `retractModule y = some m` implies `y` equals `embedModule l m` up to locations. This needs
  a location-erasure relation on the full AST.
- Parser and lowering commutation are stated but not proved (the full-layer functions do not
  exist yet).

## Checks

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.Thms
bash scripts/check-layout.sh
```
