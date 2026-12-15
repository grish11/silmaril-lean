# Phantom events and extraction in The Leaky Semicolon

**Extraction can lose the only write of a complete conditional.**
[Replaying both arms](#replaying-a-conditional) produces two phantoms
with complementary preconditions. Neither survives when the guard varies.
[Assigning a literal to the guard register first](#assigning-the-guard-register)
retains exactly one copy and preserves every projection of the original write.
Extraction preserves both induced orders on retained names. With exactly one
retained representative per real name and the draft's dependency
pullback, the extracted and real dependency pomsets have identical
action words and projected outputs.

Import [Extraction.Thms](../../../Silmaril/Semantics/PwT/Fulfillment/Extraction/Thms.lean).
The namespace is `Silmaril.Semantics.PwT.Fulfillment.Extraction`.
This API checks a supplied [presentation](../../../Silmaril/Semantics/PwT/Fulfillment/Extraction/Defs.lean).
The separate [Replay.Thms](../../../Silmaril/Semantics/PwT/Fulfillment/Extraction/Replay/Thms.lean)
derives one statement fragment in the subnamespace `Replay`.

## Pinned rules and roles

Jeffrey, Riely, Batty, Cooksey, Kaysin and Podkopaev, *The Leaky Semicolon*,
POPL 2022, **Draft Revision for Artifact Evaluation**, [pp. 18–19][po].
At `weakmemory/pwt` commit `db71212434a3d661a882c150458b4337ed68589e`,
the PDF has 645719 bytes and SHA-256
`05acd75b22a712bf67c42f210e913890915eb659925f239db8924fe5c9f6bb24`.
These rules are absent from the [pinned Coq model][coq].
The [finite-domain draft laws](../../../Silmaril/Semantics/PwT/DraftSequence/Defs.lean)
supply Def. 4.4, including false preconditions off support.
Only the domain of the `DraftRead` parameter is used. Tautology ranges
over **all** in-domain worlds.

| Draft | Interpretation on the supported names of P |
|---|---|
| Def. 7.1 M8, lines 875–878 | `merge` represents π, a supported idempotent map. Real names are fixed points. Every other name is a phantom. A simple name has no distinct preimage. The others are compound. |
| M8a | A name and its origin have equal actions. We preserve the entire Lean label and thread tag. Provenance is a separate map. |
| M8b, [line 883][extract] | At each world enabling a compound event, some phantom in its fiber is enabled. The printed connective is disjunction. |
| M9 | `po` stores the strict part of a partial order on simple names. Its reflexive closure there gives the non-strict order used in the replay sketch. |
| C3/C5, line 887 | `Presentation.Complete` requires tautological preconditions at real names and tautological termination. Phantom preconditions can vary. |
| Lemma 7.2, item 6 | `Pullback` separately asserts d < e iff π(d) < π(e) in dependency order. Def. 7.1 alone does not require this. |
| Def. 7.3, lines 916–921 | `Keep` selects every simple name with a tautological precondition, as clarified by the prose after the definition. |

Idempotence implies that phantoms are simple, their origins are compound
and compound events are real. Equal labels do not identify names.
Repeated support entries denote one occurrence. `names` filters the
finite list using a Boolean test for tautology and checks simplicity
against the **whole** input. `mem_names` requires a proof of the test's
correctness on support. The examples supply certificates. There is no
general decision procedure for tautology here.

## What survives projection

* `extract` is a finite dependency pomset. `extract_induced` identifies
  it by name with the induced subpomset of the public core. `program`
  has the same carrier and actions, ordered by strict po.
* `paths` characterizes both extracted orders by nonempty ambient paths,
  separately. If d < c < e and c is deleted, the induced edge d < e
  survives. Restricting generating edges **before** taking transitive
  closure could lose this edge. We never close the union of po and
  dependency order.
* `origin_label` preserves the full tagged action. Under `Pullback`,
  `origin_lt` preserves and reflects dependency order between any two
  retained names. Under the separate `ThreadLocal` premise,
  `program_thread` proves that po-related retained accesses have
  origins owned by the same thread. Equal tags imply no order.
* For retained endpoints, `intervening_iff` identifies an ambient,
  tautologically enabled blocking write strictly between them in po
  with a blocking write between them in the candidate. M9 makes such
  an intermediate name simple. This transfers the blocker test in
  [Lemma 5.3][internal] without selecting RF or proving the existence
  of suitable endpoints.

## The uniform witness obligation

[Lemma 7.4, lines 925–928][extract] asserts that each compound event of
a complete presentation has a phantom with a tautological precondition.
M8b and C3 give **for every world, some phantom**. The lemma needs
**some phantom enabled in every world** (`Uniform`).

The [checked example](../../../Silmaril/Proofs/Semantics/PwT/Fulfillment/Extraction/Examples.lean)
has the following roles on one thread and one location.

| Name | Action | Origin | Precondition |
|---|---|---|---|
| 0 | Write 0 | 0 | true |
| 1 | Write 1 | 1 | true |
| 2 | Read 1 | 2 | true |
| 3 | Write 1 | 1 | g |
| 4 | Write 1 | 1 | ¬g |

Real dependency order is 0 < 1 < 2. Dependencies on all names are its
pullback. Program order compares origins strictly on simple names.
Transformers are the identity and termination is true.

* For g = (r = 0), the all-zero and all-one worlds refute tautology
  of ¬g and g respectively. M8b holds and the presentation is complete.
  Only 0 and 2 survive. Both orders retain 0 < 2 across the deleted 3.
  Write 1 has no representative. This refutes the implication from the
  printed model conditions alone. The replay below uses a smaller
  model and leaves reachability of this five-name example open.
* For g = true, the retained names are 0, 2 and 3. In dependency
  order they are 0 < 3 < 2. The origin of 3 is 1. The positive test
  transports every linearization through this bijection.

For a complete presentation, `surjective_iff` proves that origin covers
every real name exactly when `Uniform` holds. Truth of each phantom
precondition being independent of the world suffices
(`uniform_of_stable`). With `Pullback`, `origin_iso_iff` additionally
requires injective provenance for a dependency isomorphism via origin.
Several retained copies of one real action would violate injectivity.
Under these hypotheses `linearization_iff` and `outputs_iff` compare
full dependency words and their images under any per-action output
projection, including silent actions.

## Replaying a conditional

Consider `if (r) { x := 1 } else { x := 1 }` with relaxed stores.
This is an **open statement**. Register r is free and is never assigned,
consistent with the at-most-once condition in [§4.1, lines 336–337][syntax].
The [proof](../../../Silmaril/Proofs/Semantics/PwT/Fulfillment/Extraction/Replay.lean)
works for every supported finite value domain and instantiates it at
{0, 1}. The parameter `a : DraftRead` supplies the domain, r and x.
No READ rule is used.

The [judgment and assembly fields](../../../Silmaril/Semantics/PwT/Fulfillment/Extraction/Replay/Defs.lean)
specialize [Fig. 1, lines 494, 505–518 and 526–529][fig] and
[Lemma 7.2, lines 897–913][extract]. Write g for the test r ≠ 0.

| Step | Names and preconditions | Rule checked |
|---|---|---|
| WRITE arms | Each has one name with true precondition. Every absent name has false precondition. | `Literal` checks W1–W5 using the public [literal store](../../../Silmaril/Semantics/PwT/DraftInit/Thms.lean) and M3a. |
| Original P | Both arms use 0. The guard at 0 is equivalent to g ∨ ¬g. | `Derives` checks I1–I6, including the full label union, exact order restrictions and I3 at every name. P is complete. |
| Replay P′ | The arms use fresh names 1 and 2. I3 gives g at 1 and ¬g at 2. | The same two WRITE rules and IF rule apply with disjoint supports. Singleton po is identity. Its union has empty strict part, as required by ≤′ = po′. |
| Extension P″ | Real name 0 and phantom names 1, 2 all map to 0. | `Witness` checks the assembly, including dependency pullback and the strict po union. The transformer is unchanged at **every** pair of indices, so item 4 needs no choice of reindexing direction here. |

Both arms transform arbitrary postconditions by the same literal update
and terminate unconditionally. I4 and I5 therefore give that update and
true termination in both derivations. Only the **real** precondition
must be tautological for completeness of P″. Completeness of P′ is
neither required by the replay nor assumed.

`reachable` proves that 1 survives exactly when g is tautological and
2 exactly when ¬g is tautological. In `free_register`, worlds with
r = 0 and r = 1 rule out the two copies respectively. M8b holds at
every world, yet the extraction is empty and origin is not surjective.
Thus Fig. 1 replay alone cannot justify Lemma 7.4. In `constant_one`,
replacing r with the literal 1 retains exactly name 1 and covers 0.

**Ownership and RF.** Every supported label is the same relaxed store
to x by thread α (`result_label` and `Literal.label`).
`stores_rf` shows that support and matching force empty RF, which
satisfies M7 and C7. `empty_respects` checks both exact restrictions
in I7. There are no internal RF endpoints or initialization events.

**Which order rule?** Lemma 7.2 cites Fig. 1, whose I6 requires the
parent order to respect both operands. [Def. 5.1, lines 760–770][mca]
adds a delay bound printed I6a, explained in terms of sequential order.
If confined to SEQ, it adds nothing to this IF. If imposed on IF as
well, `delay_iff` proves that the unordered result satisfies it exactly
when the arm names coincide. The original passes by equality. The two
fresh conflicting writes would require 1 < 2, incompatible with ≤′ = po′.
This is a Fig. 1 reachability result. It does not decide the scope of
I6a or assert membership under either MCA semantics.

## Assigning the guard register

Import [Replay.Assigned.Thms](../../../Silmaril/Semantics/PwT/Fulfillment/Extraction/Replay/Assigned/Thms.lean)
for the statement `r := v; if (r) { x := 1 } else { x := 1 }`.
Here v is a **literal in the finite value domain**. The sole register
is assigned once before use. Both arms still use the singleton WRITE
witnesses above.

| Initializer | Tautological phantom | Discarded phantom | Real origin | Stored value |
|---|---|---|---|---|
| v = 0 | 2 (else) | 1 | 0 | 1 |
| v ≠ 0 | 1 (then) | 2 | 0 | 1 |

The [definitions](../../../Silmaril/Semantics/PwT/Fulfillment/Extraction/Replay/Assigned/Defs.lean)
use [Fig. 1, lines 492, 499–503 and 526–529][fig]. ASSIGN has empty
support, true termination and transformer ψ ↦ ψ[v/r]. M3a makes its
preconditions false everywhere. The Coq profile's `Model.localInit`
has false termination and is not used.

* `prepend_seq` proves S1–S6 for this prefix and **any** lawful draft
  suffix. S4 substitutes in the suffix transformer's result, so a
  postcondition mentioning r sees the assignment too.
* `Derives.holds_pre` inverts SEQ and IF for arbitrary results with
  left and right names d and e. At every name and in every in-domain
  world, S3 reduces to I3 in the world updated at r. Exactly e is
  enabled for zero and d for nonzero. The update stays in the domain.
  Substitution preserves false, so S3 also holds off support. The
  prefix ignores the index, including [§4.7's read refinement][index].
* `reachable` proves both statement derivations and the [Lemma 7.2
  assembly][extract]. The empty prefix contributes no names, overlaps
  or pairs to sequential po. The extension preserves the same tagged
  stores and origins. M8b transports by evaluating it in the updated
  world. Empty RF is still forced and satisfies I7 and S7.
* `Witness.keep_iff` gives the table. The compound name 0 is never
  retained. `bijective` and `uniform` discharge the coverage and
  uniqueness conditions of `Presentation.outputs_iff`. The only word
  of the original dependency pomset is the singleton tagged store.
  `Witness.outputs` and `Witness.outputs_iff` give exactly its
  projected output for the extraction. The [examples](../../../Silmaril/Proofs/Semantics/PwT/Fulfillment/Extraction/Replay/Assigned.lean)
  check value output `[1]` for zero and silent output `[]` for one.

The outer SEQ delay bound is vacuous. If [I6a][mca] also governs IF,
`Replay.delay_iff` still excludes the fresh split, regardless of v.
The proof uses Fig. 1. It establishes Lemma 7.4's conclusion for
this initialized replay only.

## What a replay proof still owes

Closing a statement by **reading** r needs a separate argument.
In [Fig. 1, lines 519–524][fig], an omitted relaxed read has identity
transformer and true termination (R4c/R5a), leaving the guard free
semantically. It has no internal RF edge. For a supported internal
read, one must derive its Q precondition after initialization, justify
the matching source and local order at the split, and recompute S3
using R4a or R4b at each copy's predecessor set. In the fresh replay
of a read sequenced before the IF, ≤′ = po′ puts the read before
both copies. R4a then tests the guard under the read's value constraint.
A counterexample would need a complete extension with M8b and a
falsifying world for **each** transformed copy. No such internal-read
derivation or general theorem for closed programs is supplied here.

General replay also needs ownership and freshness at nested splits
and transport of index-dependent transformers and nonempty RF.
For Lemma 5.3,
it must find ordered witnesses in both RF endpoint fibers and exclude
intervening blockers. Applying the candidate test above additionally
requires retained witnesses. The [local-order guide](pwt-fulfillment.md#mca2-local-order)
records the unresolved scope of IF's printed I6a. No theorem here
asserts general replay, general transformer preservation, full internal
fulfillment, machine realization or RC11 acceptance.

## Reproduce

```sh
lake build --wfail +Silmaril.Semantics.PwT.Fulfillment.Extraction.Thms \
  +Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Thms \
  +Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.Thms \
  +Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Examples
lake env leanchecker --fresh Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.Thms
lake env leanchecker --fresh Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Thms
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Examples
```

[po]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=18
[extract]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=19
[internal]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=17
[coq]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Pomset.v
[syntax]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=7
[fig]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=11
[index]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=14
[mca]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=16
