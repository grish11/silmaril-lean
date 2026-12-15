# Neel Krishnaswami’s calculi and Silmaril’s SSA languages

[Neel Krishnaswami](https://github.com/neel-krishnaswami) wrote the intrinsic
calculi and their metatheory in
[ssa-v2 at 80df7eaef18731316a51ccf036a32b6eb662b033](https://github.com/neel-krishnaswami/ssa-v2/tree/80df7eaef18731316a51ccf036a32b6eb662b033).
See the [source notice](../../NOTICES/KrishnaswamiSSA/README.md) for attribution
and permission. The translations, correspondence proofs and examples here
are new Silmaril work. They leave the source judgments unchanged and reuse
[Isotope](../../Silmaril/SSA/Isotope/Thms.lean) for native syntax, typing,
semantics and compilation.

Import [`Silmaril.Calculi.SSABridge.Thms`](../../Silmaril/Calculi/SSABridge/Thms.lean).
Names below are relative to `Silmaril.Calculi.SSABridge`. The source namespace
is `SSA`, and the native languages live in `Silmaril.Isotope`.

## Syntax and substitution

The input is [`SSA.Tm S ε Γ A`](https://github.com/neel-krishnaswami/ssa-v2/blob/80df7eaef18731316a51ccf036a32b6eb662b033/lean/SSA/Iter/Syntax.lean).
[`toIter`](../../Silmaril/Calculi/SSABridge/Defs.lean) sends it to
`LetIter.LocallyNameless.Tm Empty (Op S) Γ.length`. The input variables
remain in scope even though there are no free *names*.

| Source | Native representation |
| --- | --- |
| Base, unit, product, zero, sum | `typeCode` and its inverse `sourceType` |
| Head of the context list | Last slot of `context Γ`, at index zero |
| `pop p`, `eop f` | Distinct opcodes `Op.pure p`, `Op.imp f` with translated endpoints and effects `false`, `true` |
| `let_`, `letpair` | `let₁`, `let₂`, with the second component at zero and the first at one |
| `iter` | Initialize once, return on the left, feed back on the right |
| `Tm.up` | Erase subsumption without changing the code |
| `Ren`, `Subst` | Tabulate `renMap`, `substitution` over every finite slot |

[`derivation`, `toIter_ren`, `toIter_subst`, `substitution_typed`](../../Silmaril/Calculi/SSABridge/Syntax/Thms.lean)
give exact typing data and literal commutation with native capture-avoiding
operations. [`toIter_image` and `toIter_image_pure`](../../Silmaril/Calculi/SSABridge/Image/Thms.lean)
characterize the two images by exact positional typing and, for the lower
effect, native syntactic purity. Reconstruction is existential. Internal
type annotations can disappear, so raw code does not determine a unique
intrinsic term.

## Fragments and control flow

- [`toCase_image`, `toCase_subst`, `case_representable`, `seq_representable`](../../Silmaril/Calculi/SSABridge/Fragments/Thms.lean)
  cover the pure LetCase grammar and both loop-free inclusions, including
  effectful instructions at the upper effect.
- `toParIter` uses the sequential inclusion. `recover_toParIter` recognizes
  its image, `toParIter_subst` transports substitution, and
  `toParIter_denote` preserves the monadic denotation for every parallel
  pairing. `parallel_pair` identifies parallel and sequential pairing
  for pure operands. The translation never schedules effects concurrently.
- [`toRegion`](../../Silmaril/Calculi/SSABridge/Regions/Defs.lean) compiles
  through the native CPS compiler, with the result at exit zero.
  [`toRegion_eval_iff`, `toRegion_fault_iff`, `toRegion_diverges_iff`](../../Silmaril/Calculi/SSABridge/Regions/Thms.lean)
  compare native executions in agreeing positional environments. Primitive
  returns, faults and divergence are arbitrary relations on values and states.
  `toRegion_obs_iff` preserves and reflects equality of these observations.
- `region_representable` covers all exactly typed single-exit regions here.
  `exits_representable` handles any finite ordered exit family, including
  none, using the native sum encoding and decoder. The reverse comparison
  is observational. It does not recover the original graph literally.

## Checks

```sh
lake build --wfail +Silmaril.Calculi.SSABridge.Thms +Silmaril.Calculi.SSABridge.Examples.Thms
```

[Checked examples](../../Silmaril/Calculi/SSABridge/Examples/Thms.lean)
cover pair-binder order, a compiled loop taking exactly one feedback edge
before returning its captured argument, and distinct hidden sum annotations
that erase to the same code.
