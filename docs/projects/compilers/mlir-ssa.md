# MLIR and Neel Krishnaswami’s SSA calculi

**Neel Krishnaswami** developed the intrinsic syntax used here in *ssa-v2*,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `lean/SSA/Iter/Syntax.lean`, *λ_iter, EEC with iteration, and the
label calculus* §§1–3, *λ_SSA, ordinary SSA, and the label calculus*
§§1–3, and the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The MLIR translations and correspondence proofs are new Silmaril work.
They make no corrections to the source. The native λSSA calculus follows
[Jad Ghalayini and Neel Krishnaswami](https://arxiv.org/abs/2411.09347v2).

## Pure dialects

Import [the intrinsic translation](../../../Silmaril/SSA/MLIRSSA/Thms.lean)
or [native execution](../../../Silmaril/Calculi/MLIRSSA/Thms.lean).
Names are in `Silmaril.MLIRSSA`.

* `sig S` uses each MLIR sort as a base type and each full operand/result
  profile and symbol as one pure instruction. `packet`, `gather` and
  `select` implement ordered heterogeneous tuples. Zero slots give unit,
  one gives the slot itself, two give a pair, and longer tuples associate
  to the right. `block` compiles MLIR expression tuples into intrinsic
  λ_iter. `region` compiles through native LetIter to λSSA.
* `instr M` is the graph of a total operation on encoded assignments.
  `block_eval_iff` and `region_eval_iff` characterize all finite returns.
  `region_typed` gives native typing. `validate` compares independently
  supplied regions using their finite exits in a chosen model.

The pure expression semantics can recompute a multi-result producer when
several projections are demanded. It can omit unused producers. It carries
no execution count, side effects, faults, or memory ordering guarantees.

## Control flow

The ordered interface for stateful dialects is the existing
[`Silmaril.MLIR.CF.Ordered.Cfg.run`](../../../Silmaril/SSA/MLIR/CF/Ordered/Defs.lean).
A body supplies one computation in the chosen monad on a typed input
environment. Its returned environment is the scope for the terminator.
`br` and `condBr` pass typed arguments in order. The target block sees
the edge arguments followed by the invariant entry arguments. Fuel counts
blocks and exhaustion returns `none` inside the monad.

## Check

```sh
lake build --wfail +Silmaril.Calculi.MLIRSSA.Thms
lake env leanchecker --fresh Silmaril.Calculi.MLIRSSA.Thms
```
