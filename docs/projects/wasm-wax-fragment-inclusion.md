# Wax fragment inclusion: the Wax Core Fragment inside full Wax

The **Wax Core Fragment** ([wasm-wax.md](wasm-wax.md), namespace `Silmaril.Wasm.Wax`) is a
named subset of Wax 0.3.0 ([ocsigen/wax](https://github.com/ocsigen/wax) tag `v0.3.0`, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). Full Wax ([wasm-wax-full.md](wasm-wax-full.md),
namespace `Silmaril.Wasm.Wax.Full`) transcribes the whole parsed AST. This project relates
the two ASTs with executable maps and proves how they fit together. Neither development is changed.

| Module | Contents |
| --- | --- |
| `Silmaril.Wasm.Wax.Full.Fragment.Defs` | `embedModule`, `retractModule`, `normModule`, `spliceFree`, `inImageModule` |
| `Silmaril.Wasm.Wax.Full.Relocate.Defs` | `relocModule`: location erasure for the whole full AST |
| `Silmaril.Wasm.Wax.Full.Fragment.Thms` | theorems, witnesses, `ParserSound`, `LoweringSound` |
| `Silmaril.Proofs.Wasm.Wax.Full.Fragment` | proofs: retraction after inclusion |
| `Silmaril.Proofs.Wasm.Wax.Full.FragmentImage` | proofs: the full-side image |
| `Silmaril.Proofs.Wasm.Wax.Full.FragmentParse` | proofs: parsed modules are in the domain |

## API

```lean
namespace Silmaril.Wasm.Wax.Full.Fragment
def embedModule (l : Loc) : Wax.Module → Full.Module Loc          -- total inclusion
def retractModule : Full.Module Loc → Option Wax.Module            -- partial retraction
def normModule : Wax.Module → Wax.Module                           -- `do () {…}` ↦ `do {…}`
def spliceFree : Wax.Module → Bool                                 -- no struct field named `..`
def inImageModule : Full.Module Loc → Bool                         -- the image, on the full side
def relocModule (l : Loc) : Full.Module Loc → Full.Module Loc     -- every location becomes `l`
-- and per syntax class: embedInstr/retractInstr, embedValType/retractValType, …
```

## Theorems

Every theorem holds for every location `l`. The fragment-side hypotheses are stated exactly
as they appear in Lean:

- `retractModule_embedModule` (hypothesis `spliceFree m`):
  `retractModule (embedModule l m) = some (normModule m)`.
- `embedModule_normModule` (no hypothesis): `embedModule l (normModule m) = embedModule l m`.
- `embedModule_eq_iff` (hypotheses `spliceFree a` **and** `spliceFree b`): two modules have the
  same image iff they have the same normal form. `embedModule_injective_of_norm` (both
  `spliceFree` hypotheses, plus `normModule a = a` and `normModule b = b`) is the exact
  injection on normal forms.
- `normModule_normModule` (hypothesis `spliceFree m`): the normalization is idempotent.
- `spliceFree_of_parseString` and `spliceFree_of_parseBytes`: **every module the fragment
  parser accepts is splice-free.** The lexer emits an identifier token only when its first
  character is a letter or `_`, and struct type fields are named only by identifier tokens.
  So every `spliceFree` hypothesis above holds on parsed input, as in
  `retractModule_embedModule_of_parseString`.

The image, specified on the full side without running the retraction:

- `inImageModule_iff`: `inImageModule y ↔ ∃ m, spliceFree m ∧ relocModule l y = embedModule l m`.
  This is the image up to locations. `relocModule` replaces every location in the full AST
  (all constructors, not only the fragment's) with `l`.
- `range_embedModule_iff`: `(∃ m, spliceFree m ∧ embedModule l m = y) ↔ inImageModule y ∧
  relocModule l y = y`. This is the exact image at one location.
- `retractModule_isSome`: the retraction succeeds exactly when `inImageModule` holds.
  `relocModule_of_retractModule` and `spliceFree_of_retractModule` describe what it returns.
- `inImageModule_relocModule`: `inImageModule` does not depend on locations.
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

## Explicit `()` block type: incompatibility and fix

The fragment AST distinguishes `do { … }` (`none`) from `do () { … }` (`some ⟨[], []⟩`).
Upstream does not: `parser.mly` line 474 maps an omitted block type to the empty function type,
and `typing.ml` infers results whenever they are empty. The fragment elaborator declares no
results for `()`. As a result, `fn f() -> i32 { do () { 1 } }` is accepted by the `wax` 0.3.0
release binary, with output byte-identical to `do { 1 }`, and rejected by `wax-lean`.
`normModule` is the identification that upstream makes. Lowering statements therefore use
`Wax.lower (normModule m)`. The mismatch was reported on #7679. The fragment owner has
published a fix on `wax/core-empty-blocktype` (to land after #7679): `desugar` now applies the
same `normBlockType` identification. With that fix, `Wax.lower m = Wax.lower (normModule m)`
should be provable. That law stays pending until the fix is merged and the law is checked
against it. The statements here do not depend on it.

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

These are definitions, and none of the theorems above assumes them. They stay **pending** until
`Full.parseString` and a full lowering exist and the laws are proved against them.

## Not yet done

- Parser and lowering commutation are stated but not proved: the full-layer functions do not
  exist yet.
- `Wax.lower m = Wax.lower (normModule m)` waits for the `wax/core-empty-blocktype` fix to land.

## Checks

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.Thms
bash scripts/check-layout.sh
```
