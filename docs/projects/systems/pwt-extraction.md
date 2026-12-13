# Phantom events and extraction in The Leaky Semicolon

**Extraction preserves the two induced orders on retained names.
It can lose a real access even when the supplied model is complete.**
A compound write with two complementary phantom guards gives a
[counterexample](#the-uniform-witness-obligation). With exactly one
retained representative per real name and the draft's dependency
pullback, the extracted and real dependency pomsets have identical
action words and projected outputs.

Import [Extraction.Thms](../../../Silmaril/Semantics/PwT/Fulfillment/Extraction/Thms.lean).
The namespace is `Silmaril.Semantics.PwT.Fulfillment.Extraction`.
This API checks a supplied [presentation](../../../Silmaril/Semantics/PwT/Fulfillment/Extraction/Defs.lean).
It does not replay a statement derivation.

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
  printed model conditions alone. Reachability by replay is a separate
  question.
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

## What a replay proof still owes

The next step is a derivation-indexed construction of fresh phantom
names for overlaps, ownership at nested splits, simple-name po, and
transport of the logical fields and RF through the merge map. It must
justify the dependency pullback and prove a uniform representative
where coverage is needed, or restrict the fragment. For Lemma 5.3,
it must find ordered witnesses in both RF endpoint fibers and exclude
intervening blockers. Applying the candidate test above additionally
requires retained witnesses. The [local-order guide](pwt-fulfillment.md#mca2-local-order)
records the unresolved scope of IF's printed I6a. No theorem here
asserts general replay, transformer preservation, full internal
fulfillment, machine realization or RC11 acceptance.

## Reproduce

```sh
lake build --wfail +Silmaril.Semantics.PwT.Fulfillment.Extraction.Thms \
  +Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Examples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Examples
```

[po]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=18
[extract]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=19
[internal]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=17
[coq]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Pomset.v
