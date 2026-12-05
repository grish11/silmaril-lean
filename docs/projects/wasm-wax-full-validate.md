# Wax full target: validation outside the certified core (T5)

This is track T5 of [Wax full lowering](wasm-wax-full-lowering.md). It validates the
constructs of the Wax 0.3.0 target that Silmaril's certified validator
(`Silmaril.Wasm.Validation.Check.validate?`) cannot represent:

- threads;
- wide arithmetic;
- stack switching;
- custom descriptors and exact types;
- custom page sizes and memory64 limits;
- proposal gating;
- the ordinary 3.0 instructions inside bodies that also use these proposals, through a
  module-level validator.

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

### Rule building blocks

Each rule is a `Prop` or an explicit rule table, with a checker. A theorem proves that the
checker decides the rule.

| Module | Judgement | Checker | Theorem | Upstream |
| --- | --- | --- | --- | --- |
| `Features` | `Admits en ps`: every used `Target.Proposal` is enabled. The proposals used are those of the shared `Target.Proposals` (`exprProposals`, `Module.proposals`); none are restated here. | `admits`, `firstDisabled?` | `admits_iff`, `firstDisabled?_sound`, `admits_upstream_false` | `lib-utils/feature.ml`, `require_feature` |
| `Limits` | `MemLimitsOk`, `TableLimitsOk`, `BoundedBy` | `checkMemLimits`, `checkTableLimits` | `checkMemLimits_ok_iff`, `checkTableLimits_ok_iff` | `limits`, `max_memory_size`, `max_table_size` |
| `Atomic` | `AtomicExists`, `AtomicMemArgOk`, signatures | decidable instances | `atomicExists_iff_opcode`: agrees with T1's `Atomics.table` | `check_atomic_memarg`, `Atomics.signature` |
| `Instr` | `HasType C i (t₁, t₂)` for wide arithmetic, atomics, `atomic.fence` and all stack-switching instructions; `HandlerOk` for `on` clauses | `instrType?`, `check` | `instrType?_eq_some_iff`, `hasType_functional`, `check_{ok,invalid,outOfScope}_iff` | `Add128`…`Switch`, `check_resume_table` |
| `Types` | `RecGroupDescriptorsOk`, `ContDefOk`, `SuperExtOk`, `HeapTypeOk` | `check…` | one `_iff` per rule | rec-group descriptor checks, supertype loop |
| `Subtype` | `canonTable` (iso-recursive rec-group equivalence), `TypeEnv.{eqv, defSub, heapSub, refSub, valSub, topOf}` | — | `defSub_of_eqv`, `absSub_refl` | `types.ml` |

### Mixed bodies and whole modules

Only a module with `Module.proposals = []` can be projected to `Silmaril.Wasm.Module` and
validated by the certified Core validator through T7. Every other module mixes Core and
extension constructs in the same bodies. Its ordinary instructions are therefore checked
here, by rules that state 3.0 typing over the target syntax. Results are not routed
through T7.

| Module | Contents |
| --- | --- |
| `Plain` | `plainType?`, the rule table of every ordinary instruction whose type does not depend on the operand stack. It covers numeric operators and conversions, variables, memory (`memArgOk`), tables, calls, `ref.null`/`ref.func`/`ref.eq`/`ref.test`/`ref.cast`, structs (including `struct.new_desc*`), arrays, `i31`, and SIMD. SIMD operator existence (`vecBinExists`) is stated from the specification's instruction list and cross-checked against the T1 encoder in `ModuleTests`. |
| `Body` | `checkInstr`/`checkSeq`/`checkBody`: the specification's validation algorithm over structured syntax. It tracks a polymorphic stack after unreachable code, the labels, and local initialization. It covers blocks, `loop`, `if`, `try_table`, legacy `try`/`catch`/`catch_all`, every branch including `br_on_cast*` and `br_on_cast_desc_eq*`, `return_call*`, `throw*`, `select`, `ref.as_non_null`, the conversions, `ref.get_desc` (exactness follows the operand) and `ref.cast_desc_eq`. |
| `Module` | `moduleCtx` builds the context from the shared index layout (`Target.Layout`); `checkModule` validates the module. Types are checked first: references stay within or before their group, supertypes come earlier and match (3.0 `func`/`struct`/`array`, `cont`, descriptors), descriptor clauses hold, and `cont` wraps a function type. Then imports, functions, tables with initializers, memories, tags, globals (constant expressions over earlier immutable globals), element and data segments, exports, start, and every body. |
| `Check` | `TargetCheck.validate cd`: `checkModule` as a check for `Full.emit` (#7704). It fails closed on out-of-scope. |
| `Tests`, `ModuleTests` | Rule fixtures (spec-test cases), and whole mixed modules: <br>• the reference compiler's `module.wat` payload, accepted; <br>• `families.wat` as a module (stack switching, wide arithmetic, threads, descriptors, GC, both exception forms, SIMD, memory64, branch-hinted control), accepted; <br>• 21 rejected variants, each changing one thing, with the reason checked; <br>• local initialization; <br>• canonical type equivalence across rec groups; <br>• SIMD existence against the encoder; <br>• emission through the check. |

### Verdicts and theorem scope

`checkModule` and `checkBody` return one of three classes:

- **`outOfScope`**: some expression contains an instruction that the checker does not
  cover. This is decided syntactically, before any typing (`checkBody_outOfScope_iff`,
  `checkModule_outOfScope_iff`). Every constructor of `Target.BInstr` is covered today
  (`covered_all`), so the class is empty (`checkModule_ne_outOfScope`). It stays
  separate so that new syntax is never silently rejected.
- **`invalid msg`**: some rule fails.
- **`ok`**: `checkModule_ok_iff` characterizes this class. It means two things:
  - the custom-descriptors gate passes;
  - every check of `checkCovered` passes.

Proved about the body checker:

- An extension instruction's step is exactly its `HasType` type, applied to the stack
  with subtyping (`checkInstr_of_hasType`). If it has no type, the step fails
  (`checkInstr_of_not_hasType`).
- An ordinary instruction's step is its `plainType?` rule (`checkInstr_plain`).

**Not proved:** that `checkSeq`/`checkModule` are sound or complete with respect to a
declarative typing of sequences and modules, or the specification's. They are a
transcription of the specification's algorithm and are tested. Nor is `plainType?` proved
equal to the certified Core validator's typing on the common subset; that is T7's
theorem.

### Deliberate differences from upstream

- **Atomic operations that do not exist** (`i32.atomic.load32_u`) are invalid here.
  Upstream leaves them to its encoder.
- **Table limits** may not carry a page size or `shared`.
- **`*_desc` instructions** are gated on custom descriptors directly.
- **Errors.** Checkers stop at the first violated rule, and report one message.
- **`ref.func` declarations.** These come from globals, tables, element segments, data
  offsets and function exports. The reference compiler adds the declarations itself
  (`declare_refs.ml`), so a payload with an undeclared `ref.func` is invalid here.

## Gap table

Legend: ✓ checked here, with a decision theorem for building blocks; ◐ partial; ✗ not
yet; → delegated.

| Rule | State | Notes |
| --- | --- | --- |
| Wide arithmetic, atomics, shared memory, custom page sizes, memory64/table64 bounds | ✓ | |
| Stack switching: `cont` definitions, all instructions, `on` handlers | ✓ | |
| Custom descriptors: clauses, supertype agreement, exact heap types, `struct.new_desc*`, `ref.get_desc`, `ref.cast_desc_eq`, `br_on_cast_desc_eq*`, exact allocation and `ref.func` | ✓ | |
| `br_on_cast` relaxation under custom descriptors (same hierarchy) | ✓ | `Ctx.castOk` |
| Iso-recursive type equivalence and subtyping | ✓ | `canonTable` relies on `typeRefsOk`, which `checkTypes` checks first. |
| Ordinary 3.0 instructions inside extended bodies | ✓ | `Plain` and `Body`; not proved equal to the Core validator (→ T7). |
| Operand stack, labels, unreachable code, local initialization | ✓ | Algorithmic; no declarative soundness theorem yet. |
| Legacy `try`/`catch`/`catch_all` | ✓ | `rethrow` and `delegate` are not in the target syntax. |
| Constant expressions | ✓ | Extended constants, GC allocation, conversions, immutable earlier globals. |
| Module structure: imports, tables, globals, segments, exports, start | ✓ | |
| Declarative typing of sequences, with soundness and completeness of `checkSeq` | ✗ | Next increment. |
| Agreement with `Validation.Check.validate?` on proposal-free modules | → | T7. |
| `metadata.code.*` hints (offsets, `call_targets` ≤ 100 %) | ✗ | Metadata, not payload: validation does not depend on it. Belongs with T2's writer. |
| Implementation limits (counts and sizes) | ✗ | |

## Integration prerequisites

- **Stack.** This track is stacked on #7704, which is stacked on #7691. It uses:
  - the target syntax (#7691);
  - the module shape, `Target.Layout`, `Target.Proposals`, `Target.Walk` and
    `TargetCheck`/`emit` (#7704).

  It merges after both.
- **T7.** Bridging proposal-free modules to `Silmaril.Wasm.Module` gives the certified
  verdict there. A theorem relating `checkModule` to `validate?` on that subset would
  justify using either.
- **Decompiler (#7689).** Once the decoder produces `Target.Module`, `checkModule` (with
  its exact verdict classes) and `Module.proposals` serve the input stage for modules
  beyond Core.

## Checks

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Check.Defs \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Subtype.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Features.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Atomic.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Validate.ModuleTests
```
