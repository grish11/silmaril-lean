# All-rule triples on the ghost-free RA machine

**Neel Krishnaswami** wrote *ssa-v2*, including the calculus, both RA
machines and the adequacy, erasure and relabeling proofs. See the
[notice][notice]. This independent Silmaril composition lets a closed
standard program use every typing rule and gives a framed triple on
the **non-atomic release–acquire machine** `SSA.RAV.mach`. The
partial and total contracts have different exit obligations.

## Using the three pools

Import [`Silmaril.SSA.RAGhostFree.Thms`][api] and use the namespace
`SSA.RAGhostFree`. The [definitions][defs] name the endpoints.
For a closed region `r` with one ordinary exit, the calculation is

| Pool | Machine | Tree in the initial thread |
| --- | --- | --- |
| `source r` | `(RAV.overT N).MR` | `Tree.forget (r.den …)`, with ghost nodes |
| Intermediate | `(RAV.overT N).MR` | `r.erased.tree …`, over the extended action signature |
| `target r` | `RAV.mach N` | `r.erased.den₀ …`, over base actions |

The older [segment wrappers][older] take exclusions for `eqEffectReg`
and `eqEffectLab` at both flags. Krishnaswami’s [adequacy on runs][runs]
uses his standard SC uniformity theorem and accepts **any** rule
selection `Rl`. His `CTm.perases_erased` and `overT_rstutters` give
the middle pool by [`Over.PoolTripleV.erases` or
`Over.PoolTripleTotalV.erases`][erase].
Restriction along the inclusion of base actions gives `mach`, so the
corresponding [`den₀` equivalence][restrict] gives the last row.
No excluded rule or extra uniformity premise is needed. The standard
specifications, effects and laws are fixed. Names have decidable
equality and form an infinite type.

## Contracts

Both triples take a `SSA.V029ee33c.Ref.CDerOn` derivation and
`Pre ⊆ entries P`. For unrestricted `CDer` use `h.toOn`. For the
largest admitted heap set take `Pre := entries P`. Every heap in
`Pre` must satisfy the input `P` with empty tokens and the
obligation `Obs.obs ⊤ ∅`. The view must be current on the owned
history, which erases to such a heap. The whole initial memory is
a join of that history and an arbitrary idle frame.

| Theorem | Conclusion |
| --- | --- |
| `upPre_nonempty` | A lifted precondition has a current history and view exactly when the heap set is inhabited. |
| `run_triple` | Partial typing with exit assertion `Q` gives `RPoolTripleV`. The post uses `exitPost Q (Obs.obs ⊤ ∅)`, allowing a final lockset. |
| `run_tripleTotal` | Total typing with exit assertion `obsA … ⊤ ∅ ∗ Q` gives `RPoolTripleTotalV`. The residual `exitPostT Q` is checked with `Obs.none`. Divergence and deadlock are excluded. |
| `outcomes` | At an admitted start with a partial typing, both pools are fault-free and their ordinary `outR` sets agree. |
| `exits_iff` | At the same start, the two pools realize exactly the same nominal exits **including the main thread’s view**. |

The [triple][triple] excludes faults and lets each exit choose a
representative fresh for any specified finite set. The representative
retains the idle frame, its main view extends the initial view, and
the post holds on a current subpart of the remaining memory via
`plusR` and `upQ`. The [exit proof][proof] matches the result, view
and memory together up to `Res.mk` equality. It does not identify
schedules or require identical fresh names. Partial correctness alone
allows divergence and deadlock. None of these results covers arbitrary
atomic actions or identifies the different validity interpretations.

## Executable proof checks

The [client][client] observes the empty heap at unit, then returns
unit. It recovers the grade via outer equation-effect transfer with
all rules enabled. It also applies both historical wrappers to a bare
return at a compatible selection. In the new example the owned heap
is empty and the idle frame contains a live cell. The erased pool has
an actual exit with that frame and view unchanged. The source has
a corresponding nominal exit.

Two checked negations use this exit. The bare return types from `emp` to
`emp`. This input is inhabited but lacks the obligation demanded at
entry. Its partial post cannot hold even on the empty owned heap. If the full returned assertion is treated as the
residual, the same total typing would require a full obligation at
`Obs.none`. Neither triple holds. These examples concern the stated
contracts, including their particular postconditions.

A second positive example uses Krishnaswami's [heap program][seven]
that allocates 7, reads the cell, frees it and returns the value.
`read_grade` uses his outer equation with the bare return of 7 to
transfer the latter's effect to the entire program.
`read_seven` applies the new partial triple to the erased heap program.

```sh
lake build --wfail +Silmaril.SSA.KrishnaswamiRoTot.RA.EraseTyped.Thms +Silmaril.SSA.Krishnaswami7f394f5c.RA.AdequacyRuns.Thms
lake build --wfail +Silmaril.SSA.RAGhostFree.Thms +Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqExample.Thms
p=tests/ssa/ra-ghost-free
d=.lake/build/lib/lean/$p
mkdir -p "$d"
lake env lean -DautoImplicit=false -DwarningAsError=true -o "$d/Client.olean" "$p/Client.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$p/Audit.lean"
```

The [audit][audit] inspects the raw module records and owners, checks
the proof references, and replays the reachable constants from the
public, implementation and client declarations in an empty kernel in
both import orders. It rejects unsafe or partial dependencies and any
axiom outside `propext`, `Classical.choice` and `Quot.sound`.

## Source correspondence

Krishnaswami’s `lean/SSA/RA/AdequacyRuns.lean` and
`lean/SSA/SC/Std/UnifStd.lean` are in the [7f394f5c edition][edition].
The [earlier RA guide][ra] traces the guarded and level theorems.
In `lean/SSA/RA/EraseTyped.lean`, the two `Over` transports
used here belong to the 9ba67f0f edition. The [segment wrappers][older]
cite 8f0221eb. The [heap client][seven] uses the 029ee33c edition of
`lean/SSA/SC/Std/EqExample.lean`.
The new API, matching-exit proof and controls are separate from those
ports. The Silmaril base for the comparison is
`e51d58137a107d4d92668b032fce0450f4dfc005`.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/RAGhostFree/Defs.lean
[api]: ../../../../Silmaril/SSA/RAGhostFree/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RAGhostFree/Exits.lean
[client]: ../../../../tests/ssa/ra-ghost-free/Client.lean
[audit]: ../../../../tests/ssa/ra-ghost-free/Audit.lean
[older]: ../../../../Silmaril/SSA/KrishnaswamiRoTot/RA/EraseTyped/Thms.lean
[runs]: ../../../../Silmaril/SSA/Krishnaswami7f394f5c/RA/AdequacyRuns/Thms.lean
[restrict]: ../../../../Silmaril/SSA/KrishnaswamiRelabelSound/RA/EraseTyped/Thms.lean
[triple]: ../../../../Silmaril/SSA/KrishnaswamiRuns/RA/RelabelPool/Defs.lean
[edition]: ../krishnaswami-7f394f5c.md
[ra]: ../krishnaswami-ro-tot-ra.md
[seven]: ../../../../Silmaril/SSA/KrishnaswamiRoTot/SC/Std/EqExample/Thms.lean
[erase]: ../../../../Silmaril/SSA/Krishnaswami9BA/RA/EraseTyped/Thms.lean
