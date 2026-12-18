# From guarded moves to conditional loop uniformity

[Neel Krishnaswami][notice] wrote the SSA-v2 definitions and proofs at
`76b54c824fea5b0eb3c6009760bf49f7014a9c18`. Silmaril adapts them with
his permission. **Guarded forward moves (S3) are proved. Standard SC
loop uniformity remains open.** Krishnaswami reports counterexamples to
the proposed general stage invariant (S4).

## Choose an import

| Import | Contents |
| --- | --- |
| [`Silmaril.SSA.KrishnaswamiCurrent.Thms`][current] | Moving cumulative collection |
| [`Silmaril.SSA.Krishnaswami76b54c82.Thms`][root] | This edition, [the preceding edition][previous] and the Silmaril comparisons |
| [`Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdMove.Thms`][moves] | The forward move proof and its dependencies |
| [`Silmaril.SSA.Krishnaswami76b54c82.Std.UnifHalves.Thms`][std] | The standard-heap implications and their dependencies |

The new names start with `SSA.V76b54c82`. Most are in `SC.Pool`.
Unchanged carriers keep their earlier owners. The [name index][names]
shows where to find each adapted command. These are optional imports.
The existing Lake glob builds the headers. The default targets, umbrella
imports and independent developments are unchanged.

## S3, one step or move

Read [`FwdStepOk` and `FwdMoveOk`][fwd] before applying `fwdStepOk`
or [`fwdMoveOk`][moves]. These propositions quantify over related
real and lazy states. They assume `FwdHyp`, a fitting real transition
and freshness. `FwdHyp` includes `BackHyp`, tight environment moves
(`N = B`), equivariance under permutations fixing `G`, and a result
condition connecting `Jr` to the permitted continuation `Rs`.
The move proof covers the underlying environment, all nine kinds
of rest-thread move, and continuation.

* On an environment move, retained copies and the given names must
  satisfy the copy and free-name guards. A transfer out of the rest
  also requires the renamed payload to avoid the free names.
* The renamed ID of a stopping rest thread must be private. Real
  results must satisfy `Jr`. The hypotheses on the successor rule out
  results in the rest and constrain when either pool can be empty.
* The matching move has the same mark. It can be followed by a finite
  sequence of unmarked moves. The new renaming agrees on the specified
  known names. Binding and flushing have proofs at this pin.

The weak relation adds `cpShare` (a non-environment slot holds a
share of a nonprivate free copy) and `loose` (payloads described by
a handle without a thread-table entry avoid private token names).
[`PreStart.iff_previous`][bridge] isolates the extra entry
requirement, `PreStart.apart`. The strong relation drops parked
tokens as a reason to keep a free copy. [Silmaril's comparisons][bridge]
project either relation and the strong move conclusion to `f590ad4c`
at the same states. They do not discharge any new guard.

`PreLink` tracks prediction pairs across the move. A new pair is
permitted only at entry, with the required knowledge on both sides.
`PreKn.keep` propagates knowledge and identifies the original real
name of each surviving pair. For example, away from entry the new
list can contain only old pairs.

```lean
module
import Silmaril.SSA.Krishnaswami76b54c82.Thms

namespace SSA.V76b54c82.SC.Pool
open Nom

example {𝔸 : Type} [DecidableEq 𝔸] {θ : FinPerm 𝔸}
    {before after : List (𝔸 × 𝔸)} {Dr Dl : Finset 𝔸}
    (h : PreLink θ before after False Dr Dl) {b : 𝔸 × 𝔸} (hb : b ∈ after) :
    b ∈ before := by
  rcases h b hb with old | ⟨start, _⟩
  · exact old
  · exact start.elim

end SSA.V76b54c82.SC.Pool
```

## S4, preservation over a stage

[`S4KeepOk`][inv] requires entry and preservation at qualifying
endpoints. It must also supply the guards needed to use S3. In
[`s4KeepOk_of_tree`][tree] the author reduces it to thirteen premises.

| Status at the pin | Premises |
| --- | --- |
| Proved | `S4FirstFrOk`, `S4StepCopyOk` |
| [Proved conditionally][mh] | `S4MoveHypOk` from `S4SideGiveOk`, `S4ContGiveOk` and `S4LoopNoStopOk` |
| No general proof | `S4FirstDkOk`, `S4StepFrOk`, `S4MoveFrOk`, `S4DkI2Ok`, `S4DkI3Ok`, `S4DkI5Ok`, `S4DkI6Ok`, `S4DkPrivOk`, `S4DkPreOk` |
| Reported obstruction | `S4DkI4Ok` |

Thus ten original premises and three replacement premises remain.
The [given-name theorem][given] does not by itself prove either
side-giving obligation.

**Known defect.** The second disjunct of `FwdAt.dirty` permits a
nonprivate free lock copy to stay because its part contains a share
of a nonprivate free copy. The witness can be the same lock. Two
copies can also justify each other. Neither case forces a chain to
end at a stand-in. Krishnaswami gives runs in the notes (§4.15,
discussion of S4, parts 12 and 15) that break (I4) and reports
`S4KeepOk` false in general. Deleting the parked-token disjunct and
adding `PreLink` leave this defect in place. These runs are **author
counterexamples in prose**. This edition does not prove a kernel
negation of `S4KeepOk`, `FwdRunOk` or standard `Unif`.

The quantifiers matter. [`FwdRunOk`][run] asks for **some**
strengthening of `FwdAt` with entry and matching transitions.
`S4KeepOk` uses a particular invariant and requires preservation
at **every** qualifying matching endpoint. Failure at one such
endpoint leaves open other choices of witnesses or invariant.

## Runs, markings and the standard heap

The [backward relation][back] accepts a tree continuation `dz`
where the earlier one bound a return through `fz`. The old choice
is `fun z => Tree.ret (fz z)`. Silmaril proves the equivalence for
that specialization in [`BackLib.iff_previous`][bridge].
Equivariance of a continuation is
imposed where needed. Removing `fzEq` from `BackHyp` does not
establish equivariance of arbitrary continuations.

[`Sys.Fut`][fut] allows divergence at a reachable marked state,
infinitely many marked moves, or a reachable marked bad state.
With the constantly false marking only the infinite case remains.
The stage proofs distinguish the infinite-run clause of uniformity
from divergence at a marking. [The standard instantiation][std]
proves `stageBackInfOk_std` and `stageBackDivOk_std`. Its forward
half still needs run preservation.

* Krishnaswami's `unif_std_of_run` takes two arguments, a guarded
  move theorem for `Heap.dom` and a run hypothesis for the specified
  stages. [Silmaril's `unif_std_of_forward_runs`][std] supplies the
  first argument with `fwdMoveOk`. It still assumes `FwdRunOk`.
* `unif_std_of_keep` obtains that implication from `S4KeepOk`.
  The hypothesis ranges over the stated nominal types, posts, bodies,
  maps, environments, ownership functions, gates and markings, on
  `Tree.rounds c (m + 1)` and `Tree.rounds c' (m + 1)` for every
  natural `m`. The conclusion is `(poolEqRuns 𝔸).Unif` on the
  standard SC heap.

A defect of the general invariant is not a counterexample to that
conclusion. No unconditional uniformity result for SC or RA follows.
In the earlier [SC](krishnaswami-unif-false.md) and
[RA](krishnaswami-ra-unif-false.md) soundness results, `false` is
an equation flag. Those results permit `fixUnif` at that flag under
restrictions on `acquire1` and the equation-to-effect rules.
They do not refute uniformity.

Silmaril's independent [StageLink](comparisons/stage-link.md)
and [StageBatch](comparisons/stage-batch.md) have separate imports.
See also [StageForward](comparisons/stage-forward.md) for the independent
alternative between departure of the principal and guarded batch simulations.
In particular the eventual batch threshold concerns a single loop
thread at a specified start under the hypotheses of that theorem.
[StageDemand](comparisons/stage-demand.md) gives a kernel witness
against Silmaril's stronger batch-progress test for observers waiting
for a result. Both external loops in that example have marked runs.
It does not settle Krishnaswami's stage premise.

## History and verification

These are **original compiler** inventories. Ranged names are
deduplicated. The last column counts all occurrences, including
eight repeated source names, 228 generated rule declarations
and the further helpers.

| Pin | Modules | Entries | Theorems | Ranged names | Ranged definition values | Further helpers | Total occurrences |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `f590ad4c` | 1,046 | 40,199 | 25,642 | 21,957 | 3,441 | 436 | 22,629 |
| `76b54c82` | 1,147 | 41,398 | 26,527 | 22,700 | 3,565 | 439 | 23,375 |

The **Silmaril** inventory counts declaration records across all
imported SSA headers and proof modules, including earlier editions
and generated declarations. It is larger than the original inventory.

| Pinned import | SSA modules | Entries | Theorems | Author-family theorem headers |
| --- | ---: | ---: | ---: | ---: |
| `KrishnaswamiF590ad4c.Thms` | 8,736 | 149,281 | 108,395 | 3,705 |
| `Krishnaswami76b54c82.Thms` | 9,154 | 153,973 | 112,519 | 3,889 |

The 418 new modules include 54 definition headers, 184 theorem
headers and 180 proof modules. The [ownership check][owners]
requires all 82,428 effective public names in the predecessor’s
5,485 exported Silmaril modules to keep their declarations and
owners in both orders. Across the dependency paths of the 4,692 new
entries, it checks 17,078 names and 5,418 identical repeated records.
The different proofs of 96 pre-existing equation names are outside
those paths. Any such difference on a new path fails the check.

See the [corrections and retired names](stage-history.md), the
[compiler inventories][counts] and the [reproduction instructions][tests].
The source comparison checks signatures, definition values and recursor
rules under an explicit name map. Kernel replay and transitive axiom
checks verify the proofs separately. Equality of proof terms across
compilers is outside the comparison.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[current]: ../../../Silmaril/SSA/KrishnaswamiCurrent/Thms.lean
[root]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thms.lean
[previous]: krishnaswami-f590ad4c.md
[names]: ../../../tests/ssa/cumulative/stage-names.tsv
[bridge]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Comparison/Thms.lean
[back]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyBack/Defs.lean
[fwd]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyFwd/Defs.lean
[run]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyS4/Defs.lean
[moves]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyFwdMove/Thms.lean
[inv]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyS4Inv/Defs.lean
[tree]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyS4K/Thms.lean
[mh]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyS4KMoveHyp/Thms.lean
[given]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolLazyS4KGiven/Thms.lean
[fut]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Thread/PoolStageFut/Defs.lean
[std]: ../../../Silmaril/SSA/Krishnaswami76b54c82/Std/UnifHalves/Thms.lean
[owners]: ../../../tests/ssa/cumulative/MergeOwners.lean
[counts]: ../../../tests/ssa/cumulative/stage-inventories.tsv
[tests]: ../../../tests/ssa/cumulative/README.md#stage-edition
