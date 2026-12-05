# Wax full target: validation outside the certified core (T5)

This is track T5 of [Wax full lowering](wasm-wax-full-lowering.md). It validates the
constructs of the Wax 0.3.0 target that Silmaril's certified validator
(`Silmaril.Wasm.Validation.Check.validate?`) cannot represent:

- threads;
- wide arithmetic;
- stack switching;
- custom descriptors and exact types;
- custom page sizes and memory64 limits;
- proposal gating.

The reference is `src/lib-wasm/validation.ml` of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), introduced in
[Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/). The
negative fixtures come from the WebAssembly proposal test suites that upstream vendors under
`test/wasm-test-suite/core/`.

Every rule is stated as a `Prop`, with its own executable checker. A theorem proves that the
checker decides the `Prop`. Acceptance by the T1 encoder is never used as a validity criterion.
The one place the two are compared is the atomic opcode table, and there the comparison is
proved as a theorem.

## Modules

All modules live under `Silmaril/Wasm/Wax/Full/Compile/Validate/`. Their proofs are in
`Silmaril/Proofs/Wasm/Wax/Full/Compile/Validate/`.

| Module | Judgement | Checker | Theorem | Upstream |
| --- | --- | --- | --- | --- |
| `Features` | `Admits en (Instr.features i)`: every proposal a construct uses (nested bodies and mentioned types included) is enabled. Also `limitsFeatures`, `subFeatures`, `hintsFeatures`. | `admits`, `firstDisabled?` | `admits_iff`, `firstDisabled?_eq_none_iff`, `firstDisabled?_sound`, `admits_upstream_false` | `lib-utils/feature.ml`, `require_feature` |
| `Limits` | `MemLimitsOk`, `TableLimitsOk`, `BoundedBy` | `checkMemLimits`, `checkTableLimits` | `checkMemLimits_ok_iff`, `checkTableLimits_ok_iff`, `maxMemoryPages_*` | `limits`, `max_memory_size`, `max_table_size` |
| `Atomic` | `AtomicExists op`, `AtomicMemArgOk a op m`, `atomicOperands`/`atomicResults` | decidable instances | `atomicExists_iff_opcode`: agrees with T1's `Atomics.table` | `check_atomic_memarg`, `Atomics.signature`, `access_bytes` |
| `Instr` | `HasType C i (t₁, t₂)` for wide arithmetic, atomics, `atomic.fence`, `cont.new`, `cont.bind`, `suspend`, `resume`, `resume_throw`, `resume_throw_ref`, `switch`. `HandlerOk` for `on` clauses. | `instrType?`, `checkHandler`, `check : Ctx → BInstr → Verdict` | `instrType?_eq_some_iff`, `checkHandler_iff`, `hasType_functional`, `check_ok_iff`, `check_invalid_iff`, `check_outOfScope_iff` | the `Add128`…`Switch` cases, `lookup_cont_type`, `check_resume_table` |
| `Types` | `DescriptorClauseOk`/`RecGroupDescriptorsOk`, `ContDefOk`, `SuperExtOk`, `HeapTypeOk` | `checkRecGroupDescriptors`, `checkContDef`, `checkSuperExt`, `checkHeapType` | one `_iff` per rule | descriptor clauses after `rectype`, the supertype loop, `cont` wrapping |
| `Tests` | 105 `#guard` fixtures, positive and negative | — | — | `families.wat`, spec test files cited per case |

`check` sorts every instruction into exactly one of three classes:

- `.ok s`: typed;
- `.invalid`: in scope, and no rule applies (`check_invalid_iff`);
- `.outOfScope`: Core instructions and families that are not covered yet. These are not
  claimed invalid.

### Parameters

The instruction and supertype judgements take two parameters, and every theorem holds for
every value of them:

- `Ctx.sub`: value subtyping;
- `hsub`: subtyping between defined types.

The rules use subtyping only through three operations:

- pointwise result subtyping (`result_subtype`);
- function matching (`functype_matches`);
- mutual subtyping (`result_equivalent`, for `switch` handlers).

Upstream deliberately uses mutual subtyping for `switch` handlers, as V8 does. It treats the
older written subtyping rule as unsound.

`Ctx.exactAlloc` is upstream's `allocation_is_exact`: with custom descriptors enabled,
`cont.new` and `cont.bind` produce exact references.

### Deliberate differences from upstream

- **Atomic operations that do not exist** (`i32.atomic.load32_u`) are rejected by the
  validator (`AtomicExists`). Upstream leaves them to its encoder.
- **Table limits** may not carry a page size or `shared`. Upstream's text parser never
  produces either, and no proposal Wax targets allows them.
- **`*_desc` instructions** are gated on custom descriptors directly. Upstream gates the exact
  types that their operands mention. The two agree on every module upstream accepts.
- **Errors.** The checkers stop at the first violated rule; upstream reports all of them.
  `check` reports `.invalid` without a reason. Limits report a `LimitsError`.

## Gap table

Legend: ✓ checked here with a decision theorem, ◐ partial, ✗ not yet, → delegated.

| Rule | State | Notes |
| --- | --- | --- |
| Wide-arithmetic instruction types | ✓ | Operand-count fixtures from `wide-arithmetic.wast` need sequence typing (✗ below). |
| Atomic access: existence, exact alignment, offset range, memory index, address type, signature | ✓ | `threads/atomic.wast` alignment cases |
| Shared memory needs a maximum | ✓ | |
| Custom page sizes: `{1, 65536}` and size bounds | ✓ | `custom-page-sizes*.wast`, `memory_max*.wast` |
| Memory64 and table64 bounds | ✓ | |
| `cont $y` wraps a function type | ✓ | |
| `cont.new`, `cont.bind`, `suspend`, `resume*`, `switch`, `on` handlers | ✓ relative to `Ctx.sub` | `stack-switching/validation.wast` `cont.bind` cases |
| Descriptor clauses: same rec group, reciprocal, finality, order, struct-only | ✓ | `custom-descriptors/descriptors.wast:72–220` |
| Supertype rules: `cont`, descriptor and `describes` agreement, non-final supertype | ✓ relative to `hsub` | |
| Exact heap types name defined types | ✓ | |
| Proposal gating (upstream's `custom-descriptors` gate and a per-proposal predicate) | ✓ | |
| Custom-descriptor instructions: `struct.new_desc`, `ref.get_desc`, `ref.cast_desc_eq`, `br_on_cast_desc_eq*` | ✗ | Next increment. These need the descriptor lookup `type_descriptor` and exactness rules. |
| `br_on_cast` relaxation under custom descriptors (same hierarchy instead of `rt₂ <: rt₁`) | ✗ | Next increment. |
| Exactness of `ref.func`, `struct.new`, `array.new*` under custom descriptors | ✗ | Core instructions, but typed differently when the feature is on. |
| Instantiating `sub` and `hsub` with canonical rec-group subtyping (exact types, `cont`/`nocont`, descriptors) | ✗ | Needs either a full target subtyping or the T7 bridge on the Core subset. |
| Sequence and body typing (operand stack, unreachable code, labels from blocks) | ✗ → | Core part: the certified validator via T7. Extension part: a stack checker over `HasType`, next increment. |
| Legacy `try`/`catch`/`catch_all`/`delegate`/`rethrow` | ✗ | `Silmaril.Wasm.Extensions.LegacyExceptions` has the AST and no validator. |
| Hints (`metadata.code.*`): offsets, `call_targets` ≤ 100 % | ✗ | Belongs with the T2 module writer's sections. |
| Module-level assembly: building `Ctx` from a module, imports and exports, `ContDefOk` and `SuperExtOk` over all types | ✗ | Needs T2's module shape. |
| Core 3.0 + SIMD instructions and GC supertype rules | → | `Validation.Check.validate?` (sound and complete) on `Silmaril.Wasm.Module`, through T7. Not duplicated here. |

## Integration prerequisites

- **T1 (#7691).** This track is stacked on T1's branch `wax/full-target-encoder`. It imports
  only `Target.Types.Defs`, `Target.Instr.Defs` and `Target.Atomics.Defs`. It merges after
  T1 does.
- **T2 (module shape and writer).** Module-level validation will read T2's module record to
  build `Ctx`:
  - types flattened from rec groups, with each group's base index for
    `checkRecGroupDescriptors`;
  - memories' `Limits`;
  - tag type indices.

  Nothing here depends on T2's layout yet.
- **T7 (bridge to `Silmaril.Wasm.Module`).** The Core subset is validated by the certified
  `validate?` through T7, which avoids duplicating it. T7 is also where `Ctx.sub` can be
  instantiated with certified subtyping on that subset.
- **Decompiler (#7689).** The input stage accepts only what `Binary.Core.Decode` and
  `validate?` accept. When it is extended to these families, it can use:
  - `Instr.features`, to find which proposals the decompiled Wax must enable;
  - `check`, as an exact three-way rejection class;
  - the type-definition checkers, on decoded rec groups.

  Rules are stated over `Target.BInstr` and `Target.Limits`. They serve both directions once
  the decoder produces that syntax.
- **Capabilities.** `Silmaril.Wasm.Models.Cap` already names `stackSwitching`, `wideArith`,
  `customPageSizes` and `memory64`. It does not name threads, custom descriptors, legacy
  exceptions or hints, so `Feature` is separate. A map `Feature → Option Cap` belongs with a
  module that may import Mathlib (`Models.Features` does).

## Checks

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Validate.Features.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Atomic.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Instr.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Tests
```

The closure imports only T1's target syntax and Lean core, with no Mathlib.
