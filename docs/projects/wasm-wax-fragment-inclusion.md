# Wax fragment inclusion: the Wax Core Fragment inside full Wax

The **Wax Core Fragment** ([wasm-wax.md](wasm-wax.md), namespace `Silmaril.Wasm.Wax`) is a
named subset of Wax 0.3.0 ([ocsigen/wax](https://github.com/ocsigen/wax) tag `v0.3.0`, commit
`a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`). Full Wax ([wasm-wax-full.md](wasm-wax-full.md),
namespace `Silmaril.Wasm.Wax.Full`) transcribes the whole parsed AST. This project relates
the two ASTs with executable maps and proves how they fit together. Neither development is changed.

| Module | Contents |
| --- | --- |
| `Silmaril.Wasm.Wax.Full.Fragment.Defs` | `embedModule`, `retractModule`, `normModule`, `spliceFree`, `inImageModule` |
| `Silmaril.Wasm.Wax.Full.Relocate.{Defs,Thms}` | `relocModule`, `SameUpToLoc` (from #7759) |
| `Silmaril.Wasm.Wax.Full.Fragment.Thms` | theorems, witnesses, `ParserSound`, `LoweringSound` |
| `Silmaril.Proofs.Wasm.Wax.Full.Fragment` | proofs: retraction after inclusion |
| `Silmaril.Proofs.Wasm.Wax.Full.FragmentImage` | proofs: the full-side image |
| `Silmaril.Proofs.Wasm.Wax.Full.FragmentParse` | proofs: parsed modules are in the domain |
| `Silmaril.Wasm.Wax.Full.Fragment.Parse.{Defs,Thms,Tests}` | parser commutation against `Full.parseString` |
| `Silmaril.Wasm.Wax.Full.Fragment.DecEq.{Defs,Thms}` | `DecidableEq` for the fragment AST |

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
`Wax.lower (normModule m)`. The mismatch was reported on #7679 and fixed in #7764 (merged): `desugar` now applies the same
`normBlockType` identification. Against that implementation:
- `lower_normModule` proves `Wax.lower (normModule m) = Wax.lower m`;
- `lowerValid_normModule` proves the same for the validated lowering behind `toWasm`/`toWat`.

Both assume `fieldAttrsPlain`: every attribute value is absent or a literal. `normModule` also
normalizes instructions inside attribute values, which `desugar` leaves alone, and the lowering
reads those values only as string literals.

## Parser commutation against `Full.parseString`

The full parser (#7751, `Full.Parse`) is now available, so the parser statement is stated against
it, in `Fragment.Parse`:

- `ParserAgreesOn s`: if `Wax.parseString s = .ok m`, then `Full.parseString s = .ok y` with
  `retractModule y = some (normModule m)`. `parse_commutes_of_check` adds
  `relocModule l y = embedModule l m`.
  - **Source domain:** exactly the sources the fragment parser accepts. No further restriction is
    needed, and locations are compared through the retraction, which ignores them.
  - `parserSound_iff`: `ParserSound Full.parseString ↔ ∀ s, ParserAgreesOn s`.
- `ParserCompleteOn s` is the converse: a full parse that retracts to `x` means the fragment
  parser accepts `s` with normal form `x`.
  - **Explicit restriction:** completeness needs ASCII identifiers. The full parser accepts
    XID identifiers, and the fragment lexer rejects them. `ParseTests` checks this exception.
- `checkParserAgrees` and `checkParserComplete` decide both properties for one source by running
  both parsers. `checkParserAgrees_sound` and `checkParserComplete_sound` prove the checkers
  sound, so each passing source is a proved instance.
  - The checkers compare fragment ASTs with `DecidableEq`, proved in `Fragment.DecEq`. The
    toolchain cannot derive it for the nested AST.

**What is proved and what is checked.** The universal `ParserSound Full.parseString` is **not
proved**: it would need a proof that two independent 700- and 1900-line parsers correspond.
These are proved instances:
- `Fragment.Parse.Tests` runs both checkers on all 14 programs of `tests/wax/valid`.

An offline run of both checkers over 834 files gave:

| Corpus | Files | Fragment accepts | `ParserAgreesOn` fails | `ParserCompleteOn` fails |
| --- | --- | --- | --- | --- |
| `tests/wax` (valid and invalid) | 30 (3 not UTF-8) | 21 | 0 | 0 |
| `tests/wax-full/cases` (#7697) | 410 (10 not UTF-8) | 171 | 0 | 1 (non-ASCII identifiers) |
| upstream `.wax` files at `v0.3.0` | 394 | 166 | 0 | 1 (non-ASCII identifiers) |

In total, the fragment accepts 358 sources, and both checkers pass on every one of them. The 13
files that are not valid UTF-8 were skipped, because the statement is about `String` sources.

## Lowering commutation (pending)

`LoweringSound fullLower` says: if `retractModule y = some m` and `Wax.lower m = .ok w`, then
`fullLower y = .ok w`, whatever the locations in `y`. It stays a definition, and no theorem
assumes it, until it can be connected to a real source lowering for full Wax.
`LoweringSound.embed` and `parse_lower_of_sound` show how it composes with the parser law.

## Not yet done

- The universal parser law is checked per source, not proved.
- Lowering commutation stays pending until there is a full source lowering to state it against.
- `lower_normModule` assumes `fieldAttrsPlain`. Dropping that assumption needs a congruence
  proof for `lowerCore` over attribute values.

## Checks

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Fragment.Thms
bash scripts/check-layout.sh
```
