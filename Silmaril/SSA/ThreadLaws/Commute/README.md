# Commute-local in Neel Krishnaswami’s *SSA v2*

**Neel Krishnaswami** gives the equation and its three-step derivation in
`notes/concurrent/equations.md` §4.12 at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notice](../../../../NOTICES/KrishnaswamiSSA/README.md) for
permission and third-party attribution. These are new Lean proofs over
his unchanged pinned calculus, using his `CLaw`, `CDer` and `EqSem.pool`.
The framing and effect calculations follow `CDer.forkBoth` and
`CDer.par_of_join` in `lean/SSA/Conc/MetaDerived.lean`.
The [fork laws](../README.md) document the pool simulations and the
correction to the raw fork-join statement.

## The four terms

Import [Thms.lean](Thms.lean). All names below are in
`Silmaril.SSA.ThreadLaws.Commute`. [Defs.lean](Defs.lean) encodes the
following terms with typed de Bruijn variables.

| Term | Computation | Step to the next term |
|---|---|---|
| `left` | Run `c`, bind the result `x` of `d`, run `r(x)`. | Fork-first backwards |
| `early` | Fork `c` as `a`, bind `x` from `d`, join `a`, run `r(x)`. | Fork-past |
| `late` | Bind `x` from `d`, fork `c` as `a`, join `a`, run `r(x)`. | Fork-join under the binder |
| `right` | Bind `x` from `d`, run `c`, run `r(x)`. | |

In `early` the handle is at index 1. In `late` it is at index 0.
Swapping the binders turns `r.ren Ren.wk.lift` into `r.wk`,
so both orders pass the result of `d` to `r`. The fresh id is
unavailable in `d` and `r`. The result of `d` is unavailable in
`c`, `P` and `Q`.

## Inputs and conclusions

- `c` is totally typed from formula `P` to formula `Q`, with unit
  result. `P` must be precise in every variable environment. Precision
  selects a unique child subpart of a given part. There is no precision
  premise on `Q`.
- `d` is totally typed from assertion `D` to `U(x)` with arbitrary
  result type. Both regions are `CTm.Local`, excluding thread and lock
  operations and inhale. The continuation may use any operation.
- For an arbitrary frame `F`, the input is `P ∗ (D ∗ F)`. The only
  typing needed of `r(x)` is partial, from `Q ∗ (U(x) ∗ F)` at the
  weakened exit type `L.wk`. Neither complete program need terminate.

`derive_framed` constructs a pinned `CDer (.eqReg true …)`.
`derive` absorbs the frame in `D` and `U`. `typings` gives partial
derivations of all four terms with explicit effects, even without locality.
To weaken derivations under the binders, supply `CLaw.SubstClosed`.
In the standard model use `CLaw.substClosed Std.ax_substClosed`.
Framing `obs(Q.lv, ∅)` supplies the total child judgment of fork-first.
The parent retains the handle across `d`. The `thenReg` effect bound
using `𝓔.inhale` forgets effect predicates at a sequence boundary.
It adds no instruction. The outer equation does not transfer effects.

`pools_framed` and `pools` take `CValidRegT` for the two regions and
`CValidReg` for the continuation. They construct the intermediate
validities and prove `CEqReg (EqSem.pool …)` without an axiom family,
effect algebra or law record. Use `SSA.Ref.ceqReg_pool_iff` to recover
both partial validities and `PoolEqAt`. Machine equivariance, no invention
of names, W1 and locality of machine actions are required. This equality
compares `Ends`, `Covers`, `DivAt` and `Infs` in arbitrary admissible
environments. It does not identify schedules or assume fairness.

The separate pool lemmas `first`, `past` and `finish` require total
validity and locality of the child alone, the parent prefix alone and
neither region, respectively. The last step uses the fork-join law for
typed bodies. It does not assume the false unrestricted raw tree law.

## Revision boundary

At the pin, `lean/SSA/Conc/EqLaw.lean` asks for a totally typed
child from `obs(Q.lv, ∅) ∗ P`. Krishnaswami’s later revision
`f22cbc863cd998f78c6670583184755cdb6031e8` explains the more general
rule in `notes/concurrent/equations.md` §4.12. There the child may
also assume a pure fact `Φ` entailed by the entire incoming assertion.
The proof above uses no such fact. It gives the case where `Φ` is true,
without changing the pinned rule or claiming the generalization.

## Check

```sh
lake build --wfail Silmaril.SSA.ThreadLaws.Commute.Thms
lake env leanchecker --fresh Silmaril.SSA.ThreadLaws.Commute.Thms
```
