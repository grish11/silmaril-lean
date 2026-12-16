# Deriving concurrent havoc laws

**Neel Krishnaswami**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA) for provenance.
The results in [HavocDerivations](../../../../../Silmaril/SSA/HavocDerivations/Thms.lean)
are new proofs using the original concurrent calculus.

## What L1 establishes

In `notes/concurrent/equations.md` §4.8 the two rules concern a precise
heap predicate `Q` separate from the action's declared precondition.
`model.md` I5 and `theorems.md` L1 concern validity. Neither rule is
a constructor of [CLaw](../../../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean)
or [Std.ax](../../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean).
That omission alone cannot establish independence.

The [contexts comparison](contexts.md#laws) covers the earlier semantic
proofs under moving frames. With both endpoint validities,
`Motion.standard_commute` gives typed and open-pool equality for every
standard primitive except free. `Motion.standard_past` includes free.
`ActionRules.Laws` adds the two schemata as signature rules.
The derivations below use `CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)` instead.
They work at both equation flags, including `false`, which disallows
the laws of threads and locks.

## Pinned derivations

Write `H` for havoc of `Q`, `A` for the action and `r` for the
suffix. The ghost predicate is weakened under the action result.
[Input](../../../../../Silmaril/SSA/HavocDerivations/Defs.lean)
splits as `liftA (Q ∗ Pre) ∗ F`, for any concurrent remainder `F`.
Use `CDer.eqConseq` for a stronger input. Partial typing of the suffix
at the split postcondition suffices. It may use the response, diverge
or contain thread operations.

| Source rule | Original-signature result | Proof |
| --- | --- | --- |
| Commute-havoc, `H A r = A H r` | [`read_commute`](../../../../../Silmaril/SSA/HavocDerivations/Read/Thms.lean) for arbitrary precise `Q` | The read's ghost argument witnesses the contents. Substitute it in the suffix, forward both reads and use congruence below havoc. |
| Havoc-past, `H A H r = A H r` | `read_past` at the same split | Forward the read, apply idempotence and restore the read. |
| Havoc-past with free | [`free_past`](../../../../../Silmaril/SSA/HavocDerivations/Free/Thms.lean) when `Q` entails `ptAny x` | Convert free to exhale and exchange the two exhales. Cancel the leading havoc before removal of its own cell by `havocFree`, weakening and congruence. Reverse the exchange. |
| Free on the two-cell separating input | `repeated` proves absorption. [`FreeGuard.not_pinned`](../../../../../Silmaril/SSA/ContextsComparison/FreeGuard/Thms.lean) excludes exchange. | The same terms, input and exit as `FreeGuard.repeated`, which uses the extended signature. |

## Reducing the remaining cases

[`response_iff`](../../../../../Silmaril/SSA/HavocDerivations/Response/Thms.lean)
is an exact test for the split contracts above. Fix an action, arguments,
a precise `Q`, any heap assertion `R` entailing the declared precondition,
two placements and a flag. The equation for **all** frames, exits and
suffixes typed at `liftA (Q ∗ Post) ∗ F` is derivable exactly when it
is derivable for the suffix returning the response at `liftA (Q ∗ Post)`
with input `liftA (Q ∗ R)`. The forward construction `of_response` uses
the frame rule, stoup substitution and application β. The reverse
direction specializes to emp. `past_of_exchange` needs only exchange
at the suffix in question and a typing of the unmodified call.

Use `Placement.before` versus `.after` for exchange and `.both` versus
`.after` for absorption.

| Further derived cases | Scope |
| --- | --- |
| [`read_any`](../../../../../Silmaril/SSA/HavocDerivations/Unknown/Thms.lean) | The cell contents are unknown. Open the value existential, apply the known read proof, then close by `CDer.eqEx`. The suffix can rely on the cell holding the returned value. |
| [`write_same`](../../../../../Silmaril/SSA/HavocDerivations/Write/Thms.lean) | The cell already holds the value written. Rewrite the returned unit value in the test, apply `Std.ax.writeSame` and transport by `of_response`. |
| [`empty_placement`](../../../../../Silmaril/SSA/HavocDerivations/Empty/Thms.lean) | Any primitive, even free, when `Q` entails emp. `erase_empty` generalizes the unused fresh name argument behind `DeterministicRule.exhale_choice` to arbitrary typed suffixes. |
| `available_iff_emp` | A precise unit refill available next to **every** heap is exactly emp. Apply availability next to a member of `Q`. Precision identifies the two parts of the resulting split. Disjointness forces their domain to be empty. |

## Allocation

[`alloc_commute` and `alloc_past`](../../../../../Silmaril/SSA/HavocDerivations/Allocation/Thms.lean)
work when `Q` entails `ptAny l`. The suffix can use the returned
name and both cells. The proof moves the two halves of the reset
separately.

1. `inhale_alloc` expands allocation into a fresh name and an
   inhale, then exchanges the two inhales. This works for an
   **arbitrary** heap predicate, even when it can block.
2. `exhale_alloc` identifies removal of the restricted cell with
   free, then commutes free with allocation. The original
   `Std.ax.commute` supplies the latter step.
3. Idempotence yields absorption. No step erases the fresh address
   from the result or requires the release window to be invisible.

## Limits

No general derivability or independence conclusion for changing
writes, scheduler choice or arbitrary multi-cell predicates at
free and allocation follows from these proofs. The read proof uses the specified
postcondition, which includes equality with the witness. The free
proof needs no separate precision premise because the named-cell
predicate determines the split.

## Check the API

```lean
module
import Silmaril.SSA.HavocDerivations.Thms

#check SSA.HavocDerivations.read_commute
#check SSA.HavocDerivations.read_past
#check SSA.HavocDerivations.free_past
#check SSA.HavocDerivations.repeated
#check SSA.HavocDerivations.response_iff
#check SSA.HavocDerivations.read_any
#check SSA.HavocDerivations.write_same
#check SSA.HavocDerivations.empty_placement
#check SSA.HavocDerivations.alloc_commute
#check SSA.HavocDerivations.alloc_past
```

The [client](../../../../../Silmaril/SSA/HavocDerivations/Tests.lean)
returns the actual value read and compares both laws on the two-cell
input. Run from the repository root.

```sh
lake build --wfail +Silmaril.SSA.HavocDerivations.Tests
lake env leanchecker --fresh Silmaril.SSA.HavocDerivations.Thms
```
