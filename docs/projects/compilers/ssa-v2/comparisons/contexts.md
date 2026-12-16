# Concurrent contexts in Neel Krishnaswami’s SSA

**Neel Krishnaswami** wrote the calculus, machine and pinned proofs at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[declaration index](../declarations.tsv). The counterexample and the two
T3 corollaries below are new Silmaril proofs.

## Adequacy

Compare concurrent model §§5.11–5.13, theorems P4, P6–P7 and T1–T5.
The two positive T3 results use **either** standard equation flag, even
with effect transfer inside the derivation. Neither needs a depth bound.

| Claim | Evidence and scope |
| --- | --- |
| D1–D7, D13(a), T1/T1′ | [Safety and total progress](../../../ssa-closed-pool-safety.md) use the tree monad, framed triples, determined splits and preservation of a good pool. Closed standard total progress requires restoration of the initial obligations. K8 ranges over all schedules. |
| D8–D12, T2/T4 | [Mixed soundness](../../ssa-outer-soundness.md) uses valid specs, signature laws at typed equality, local equivariant actions, no invention, W1, W2 and precise locks. Inner equations allow effect transfer. P7 yields pool equality. Unrestricted outer transfer fails for all three predicates. Embedded trees admit reflection if empty tokens are admissible at each tested heap. |
| D13(b), T3, pinned grammar | [`pinned_ctxEq`][api] applies P6 to both valid regions and their pool equality. `Pool.Fill.CtxEq` quantifies over safe non-stopping `Pool.Holed` programs with an initially empty token part, known filling, heap and frame names, and compatible heap frame. |
| T3, typed syntax | [`typed_out`][api] uses [coverage](../../../ssa-context-holes.md) and P5. Any typed region context, admissible environment, heap with empty tokens and an allowed obligation, and compatible frame suffice. Both runs are fault-free and have identical outcomes including divergence. These observations omit deadlock. |
| P4/T3 representation | **False for exact trees.** [`not_holed`][api] refutes even entry-by-entry representation. [`covered`][api] gives the repair on equivariant, obligation-independent fillings. P4 substitution *within* each grammar still holds. |
| T5 | [`EffectResults.standard`](../../../ssa-effect-results.md) starts a closed single-exit typing with empty tokens. Nonblocking gives some outcome, determinism a singleton (possibly divergence), read-only an unchanged heap and no bound names on exit. Possible progress allows blocked paths. |
| Converse of P6 | [`ConcurrentCompleteness.not_complete`](../../../../../Silmaril/SSA/ConcurrentCompleteness/README.md) separates closed observations from open ends recording live lock formulas. Hiding formulas or requiring destruction changes the question. |

### Why an entry-specific representative still fails

The [context][defs] inhales a cell at its argument, with contents zero
or one, then calls the hole. Either transition returns unit. The context
typing frames the obligation away on zero and passes it on one. The
hole's contract admits the corresponding token only. Both a return and
a silent infinite loop have the same partial typing and effect.

Suppose a single pinned program agrees with plugging these two terms
at address 1 on the empty heap. Give it a valid filling that returns
without the token and loops with it. [Path replay][replay] through
every constructor, including least fixed points, forces a returning
path on zero. The resulting tree sees the same unit response on one.
Replaying there forces the loop substitution to return. This contradicts
its denotation. [`no_representation`][api] allows arbitrary known names
and both postconditions. The example leaves representation **modulo
observations**, and substitution in arbitrary coinductive hole trees
outside the two inductive grammars, undecided.

## Fairness

The fork plan §§4, 7 proposes a scheduler and a memory condition.
See the [proofs and literature](../../../ssa-fair-pools.md).

| Interpretation | Result and limit |
| --- | --- |
| Abstract scheduler | `scheduled_iff` needs finite eligible sets per turn. Enabled-only ageing gives weak fairness in general and exactly strong fairness on blocking source pools (`Path.aged_iff`). Under equivariance `runFair_eq` preserves finite exits and faults. Divergence can be reachable bottom inside one turn or an infinite fair schedule. |
| Stage 8–9 CAS | A reachable retry suffices for possible infinite spinning. Weak scheduling, eventual propagation of stable timestamp lower bounds and `Unblocked` give `FairDiverges.project` to *possible* table divergence. Abstract totality excludes that divergence. Even strong scheduling with newest messages can starve an acquirer (`fork_starvation`). |
| Legal resource transfers | `Owed.eventual` needs a live eligible owner, weak fairness and a natural rank decreasing on owner turns or transfers while pending. Strong acquisition requires publication or a duty whenever still waiting. Weak acquisition needs persistence after publication. Physical probes count as turns even when no resource transfers. |

**Research.** Physical scheduling does not by itself guarantee acquisition.
A transfer theorem with additional contention assumptions, equivalence to
graph fairness, and a treatment of cyclic duties beyond natural ranks remain open.

## Public client

Build with `lake --wfail build +Silmaril.SSA.ContextsComparison.Thms`.
Save the block as `Example.lean` and run `lake env lean Example.lean`.

```lean
module
import Silmaril.SSA.ContextsComparison.Thms

open SSA.ContextsComparison

example : SSA.Ref.ContextHoles.Covers (L Δ) pre id (.reg (L Γ) context initial) := covered
#check not_holed {1}
#check pinned_ctxEq
#check typed_out
#print axioms no_representation
```

[defs]: ../../../../../Silmaril/SSA/ContextsComparison/Defs.lean
[api]: ../../../../../Silmaril/SSA/ContextsComparison/Thms.lean
[replay]: ../../../../../Silmaril/Proofs/SSA/ContextsComparison/Replay.lean
