# Reads-from on PwT results and their operands

**The pomset order and labels determine at most one complete MCA1
reads-from relation.** A read can have no source even when several earlier
writes carry the right value. In every full schedule of a fulfilled result,
the source is the last preceding write to the same location.

Import [Fulfillment.Thms](../../../Silmaril/Semantics/PwT/Fulfillment/Thms.lean)
in the namespace `Silmaril.Semantics.PwT.Fulfillment`.
The [definitions](../../../Silmaril/Semantics/PwT/Fulfillment/Defs.lean)
constrain a given [named model](pwt.md#named-models-and-semantics).
They leave its order, preconditions, indexed transformers and termination
unchanged. Membership of a statement in the concurrent semantics is a
separate question.

For [composition](#restriction-and-gluing), import
[Fulfillment.Composition.Thms](../../../Silmaril/Semantics/PwT/Fulfillment/Composition/Thms.lean)
in the same namespace. **Exact restriction preserves the edge rules.
Read coverage descends only when sources stay inside the operand.**

For [MCA2 local order](#mca2-local-order), use
[Fulfillment.MCA2.Thms](../../../Silmaril/Semantics/PwT/Fulfillment/MCA2/Thms.lean).
The sequential rules allow a read to precede its source in the pomset.
The proof about the last preceding write above uses MCA1 rule M7c.

## Source and scope

Jeffrey, Riely, Batty, Cooksey, Kaysin and Podkopaev, *The Leaky Semicolon*
(POPL 2022), [Draft Revision for Artifact Evaluation, pp. 16–17][draft].
At `weakmemory/pwt` commit `db71212434a3d661a882c150458b4337ed68589e`
the PDF has 645719 bytes and SHA-256
`05acd75b22a712bf67c42f210e913890915eb659925f239db8924fe5c9f6bb24`.
The [Coq src tree][src] is `e9d0463aff5684f4d532bafc842c16fec37d70af`.
[Action.v][action] defines matching and blocking.
[Pomset.v][model] and [Semantics.v][rules] provide the underlying
well-formedness, completeness and statement rules. They have no RF field
or concurrent fulfillment judgment. The additions here leave the
[Coq inventory](pwt.md#coverage-by-source-file) unchanged.

| Draft clause | Lean interpretation |
|---|---|
| Def. 4.1, matches and blocks | `Action.matchesRead` checks write to read, equal location and value. `blocks` drops the value test. Modes, strength, exclusivity and thread remain in the labels. |
| Def. 5.1, M7 through M7b | `Common P rf` requires both endpoints on support, at most one write per read, matching and `Separated`. One write may supply several reads. |
| M7b | For each blocker c of e and source d, c ≤ d or e ≤ c. Equality is by name. Strict order is `P.dep`, the order of `P.core` transported through `P.index`. |
| M7c and C7 | `M7` adds d < e. `Covers` requires a source for each supported read. `Complete P rf` combines both with `P.Complete`, including `P.WF`, in the Coq profile. |
| Fig. 1 and Def. 5.1, P7/S7/I7 | `RespectsBoth` equates each operand relation with the parent relation restricted to that operand's square. |
| Def. 5.2 | `Common` isolates the result clauses retained when M7c is removed. `MCA2.ParallelOrder` and `MCA2.SequenceOrder` check P6a/b and S6a/b at a given split. |
| Lemma 5.3, external alternative | `External P d e` is order and separation. `Source` also checks matching. An external fulfillment need not have different thread tags. |

Repeated support entries denote one occurrence. Distinct names with the
same label remain distinct. Every supported blocker counts, including a
hidden write. No initial write is supplied implicitly. There is no guard
filter, assumption of total program order, or unfolding of shared names.

## Why the source is forced

By `blocker_before`, a blocker strictly before the read must be at or
before the source. Two external blockers would each precede the other
unless they were the same name (`external_unique`). Thus even before
checking values there is at most one such write. By `m7_iff`, exactly
the subrelations of `Source P` satisfy M7. By `complete_iff` and
`exists_complete_iff`, a complete model admits a complete RF iff
`Source P` covers its reads, in which case RF equals it pointwise.
`source_equiv` transports this criterion for each edge across model
equivalence.

For the draft's publication example, name the writes to x by d and c,
the release write and acquire read of y by a and b, and the read of x
by e. Given d < c, c < a, b < e, a rf b and c blocking e,
`publication` excludes d rf e. The three intra-thread edges are
hypotheses. Deriving them requires the draft's delay rule.

The [examples](../../../Silmaril/Proofs/Semantics/PwT/Fulfillment/Examples.lean)
use two incomparable, identically labelled writes and a repeated support
entry. With the read after both writes, neither can satisfy M7b. With
the read before both, either choice satisfies `Common` and C7 and forms
a cycle with the order. Neither satisfies M7c. These complete models
illustrate the limits of the result clauses alone.

## Restriction and gluing

[Fig. 1, p. 11, line 494][fig1] defines “respects” by inclusion
R ⊇ Rᵢ and equality R ∩ (Eᵢ × Eᵢ) = Rᵢ.
[Def. 5.1, p. 16, line 761][draft] requires this for both operands
of PAR (P7), SEQ (S7) and IF (I7). In the
[Lean definitions](../../../Silmaril/Semantics/PwT/Fulfillment/Composition/Defs.lean),
`Respects rf A ra` states the equality pointwise on all names. This also
implies inclusion and excludes unsupported pairs in ra.

Each existing `Par`, `Seq` or `Branch` witness supplies `union` and
`labels`, hence [induced projections](../../../Silmaril/Semantics/PwT/Sequence/Thms.lean).
The following results apply to all three. Only PAR requires disjoint
supports. They use the given order and full labels and leave the logical
fields of every model alone.

### From parent to operands

Under `Projects P A`, `common_respects` and `m7_respects` transfer
the corresponding edge rules to any respected ra, in particular
`restrict A rf`. Given `Common P rf` and parent coverage, operand
coverage holds iff every parent edge into A starts in A
(`covers_respects_iff`). Injectivity prevents a second, local source
from replacing a crossing one. For a fulfilled parent,
`complete_respects_iff` additionally requires `A.Complete`.

Restrictions through nested supports agree with direct restriction
(`respects_via`). Given M7 on P and an induced intermediate union Q,
`factor_iff` constructs its M7 relation by restriction. With both
inner `Seq` judgments and their projections into P, `seq_rebracket`
lifts Coq-profile rebracketing to S7, preserving the parent and all
three leaf relations. No intermediate C7 premise or draft delay rule
is used.

### From prescribed operands to a parent

For a fixed union P of A and B with matching labels, let L = ra ∪ rb.
The only pairs free to be added go between A-only and B-only names,
in either direction (`respects_decompose`). If a read is shared, each
incoming edge must already belong to at least one operand
(`shared_target`). If both endpoints are shared, **both** operands
must agree about the edge, including its absence (`respects_agree`).

Let U be `glue A B ra rb (Source P)`, which adds to L every free pair
that is a source in P. By `m7_gluing_iff`, a relation satisfies M7 and
respects both operands **iff** it lies between L and U by inclusion
and all three compatibility checks pass.

1. Each prescribed relation satisfies M7 in its own model.
2. The relations agree on the square of the overlap.
3. For each prescribed edge d → e, every blocker c outside its operand
   satisfies c < d or e < c in P. An incomparable blocker can also
   invalidate the edge. This is precisely the extra M7b obligation
   (`separated_iff`, `source_iff`).

Global source uniqueness rules out conflicts between surviving edges.
By `exists_complete_gluing_iff`, a complete extension exists exactly
when the checks pass, P is logically complete and U covers its reads.
Then U is the unique complete relation. If both operands already cover
their reads, `covered_gluing_iff` forces the extension to be L, still
subject to compatibility and parent logical completeness.

### Why union alone fails

The [checked PAR example](../../../Silmaril/Proofs/Semantics/PwT/Fulfillment/Composition/Examples.lean)
uses identity transformers and tautological preconditions and termination.
All accesses are to the same location with value 7.

| Model | Order | Complete RF |
|---|---|---|
| A | write 0 < read 2 | 0 → 2 |
| B | write 1 | empty |
| P | write 0 < write 1 < read 2 | 1 → 2 |

The numbers are names. P's RF restricts to empty on both sides, losing
C7 in A. Conversely, preserving A's complete RF is impossible even for
a partial M7 extension because write 1 intervenes. A separate overlap
check rejects prescribing 0 → 2 on only one of two identical supports.
These are model examples with no primitive statement-membership claim.

## MCA2 local order

[Def. 5.2, p. 17, lines 811–817][mca2] removes M7c and lists four
local clauses. We retain M7b as printed, even though the preceding
prose discusses relaxing global blocking. [Def. 5.1, lines 761 and
769–772][draft] labels the unconditional delay rule I6a and describes
it as sequential. We compare that bound (`DelayOrder`) on a SEQ split
with S6a/b as its relaxation, following lines 805–809. Imposing the
unconditional bound as well would rule out the reversal below. We
leave the application of I6a to IF open. I7 still requires exact RF
restriction, including agreement on coalesced endpoints.

The [local predicates](../../../Silmaril/Semantics/PwT/Fulfillment/MCA2/Defs.lean)
use the given operand supports and parent order. For d in A and e in B,
the rules are as follows.

| Clause | Obligation in the parent |
|---|---|
| P6a/b | d rf e implies d < e, and e rf d implies e < d. |
| S6a | If d delays e, then d rf e or d ≤ e. |
| S6b | If d blocks e and c rf e, then d ≤ c for every such c. |

`ordinary` identifies the supported modes and kinds of [§4.1–4.2][actions].
`delays` implements Def. 4.1 on these fixed-location actions, including
coherence, synchronization and SC access pairs. For example, it orders
into a release write and out of an acquire read even at different
locations. The Coq `syncDelays` tests can differ. The Boolean functions
are total, but we ascribe no draft meaning here to RMWs, other IMM
modes or computed addresses. Label equality across a split preserves
location, value, mode and thread.

### Exact comparisons

* With label agreement and `Common`, `s6b_of_s6a` derives S6b. A
  blocker delays the read and cannot equal it. Either the blocker is
  the source by injectivity or it precedes the read and M7b places
  it at or before the source. This proof depends on retaining M7b.
* With M7, `seq_iff_delay` equates S6a/b to the unconditional delay
  bound. Without M7c, `forward_unique` still forces any two left
  sources for the same right read to coincide across proposals.
  `excludes_earlier` rules out an initializer strictly before a
  blocking left write, regardless of the initializer's value.
* On a union with matching labels, exact RF restrictions and parent
  `Common`, `m7_iff_parallel` equates global M7 to operand M7 on
  both sides plus P6a/b. This uses the decomposition into local and
  crossing edges. A PAR judgment also requires disjoint supports.

P6a/b concern the split, even for equal thread tags. Under the extra
hypothesis of a uniform thread tag on each side, `par_source_of_threads`
proves that any RF edge with different endpoint tags has an external
source. The Coq PAR rule supplies no such ownership partition. No name,
including one tagged `initThread`, receives an implicit order or value.

### Literal initialization and a reversed edge

The [initialization theorems](../../../Silmaril/Semantics/PwT/Fulfillment/MCA2/Initialization/Thms.lean)
use the public [draft InitSeq judgment](../../../Silmaril/Semantics/PwT/DraftInit/Thms.lean).
It fixes one thread, one location, one literal write h of value i in
the finite domain, and a READ operand B. By `init_rf_iff`, `Common`
and C7 hold exactly when every read label carries i and RF consists
of all pairs (h, e) for e in B. Both operand restrictions are empty
and S6a/b follow (`init_local`). MCA1 additionally requires h < e
for every such e (`init_m7_iff`). Logical completeness on the domain
is a separate condition, equivalent here to one distinct read name.

The [checked examples](../../../Silmaril/Proofs/Semantics/PwT/Fulfillment/MCA2/Examples.lean)
use ordinary accesses on one thread. In `draft_reversal`, the domain
is {0, 1} and the program writes 1 then reads 1 with acquire mode.
The draft initialization judgment, domain completeness, `Common`, C7,
S7 and S6a/b hold with write 2 supplying read 1 and **1 < 2**.
M7c fails, just as line 817 allows.

A separate Coq-profile denotation (`distinction`) includes an earlier
ordinary write of 0 and uses relaxed accesses throughout.

| Order being considered | Actions with names |
|---|---|
| Statement sequence | 0 writes 0, then 2 writes 1, then 1 reads 1 |
| Full pomset linearization | 0 writes 0, then 1 reads 1, then 2 writes 1 |

Both splits satisfy S7 and S6a/b. The result is logically complete
and RF 2 → 1 satisfies `Common` and C7. No complete MCA1 relation
exists on this order. `schedule_counterexample` exhibits the full
linearization and excludes **every** preceding matching write. S6b
compares the blocker to the source and does not place that source
before the read. P6a/b would forbid the crossing in either orientation
of a parallel split. These checks make no RC11 or machine execution
claim.

## Linearizations and the single-cell comparison

[Machine.PwTTrace.last_write](../../../Silmaril/Machine/PwTTrace/Fulfillment/Thms.lean)
takes any bijection witnessing `Schedule`. M7c puts the source earlier.
M7b puts every earlier same-location write at or before that source.
The theorem retains the RF names and matching labels before any output
projection. By [schedule_iff](pwt-observations.md#from-event-names-to-words)
this applies to core linearizations. It supplies no machine path in general.

The [cell theorems](../../../Silmaril/Cerberus/Bmc/PwTCell/Fulfillment/Thms.lean)
use exactly the [three-vertex comparison](pwt-observations.md#a-checked-three-vertex-comparison).
For the original two-name denotation, `result_fulfilled_iff` requires
the returned byte r to equal the stored byte v. By `fulfilled_observes_iff`,
this extra condition on observation is equivalent to realization by the
specified byte machine from i to v, for any output projection.

For a selector comparison, [withInitial](../../../Silmaril/Cerberus/Bmc/PwTCell/Fulfillment/Defs.lean)
adds the hidden, active initial NA store as a plain write on `initThread`,
with byte i and name 2. This convention is specific to the example.
The order is 2 < 0 < 1. The logical fields come from the original model.
`initial_projects` proves that ordinary names retain their labels and
induced order. `initial_complete` proves completeness on the larger
support. There is no claim that the enlarged model denotes the statement.

`selected_rf` checks both endpoints against the candidate's raw RF matrix.
`selected_iff` and `fulfilled_iff_accepted` compare each selector,
for arbitrary i, v, r in `Fin 256`.

| Source vertex (name) | MCA1 result conditions | Pinned RC11 verdict |
|---|---|---|
| 0 (2), r = i | Fails M7b because of write 0, even if i = v | Inconsistent |
| 1 (0), r = v | Pass | Accepted |
| Other choices | Fail matching | Witness rejected |

The [client checks](../../../Silmaril/Proofs/Cerberus/Bmc/PwTCell/Fulfillment/Examples.lean)
cover equal payloads and the stale read with i = r = 0 and v = 1.
This comparison depends on the fixed carrier, labels, order, guards and
clocks of that example. It gives no general RC11 or PwTer equivalence.

## Next prerequisites

1. Combine the local predicates and P7/S7/I7 with draft transformer
   derivations in a concurrent statement judgment. Resolve the scope
   of I6a and track the operand split and ownership at each node.
2. The MCA1 gluing interval uses M7c for global source uniqueness.
   MCA2 still needs injectivity and validation of sequential RF during
   construction ([p. 17, lines 819–824][mca2]). Uniform thread tags
   alone cannot establish the internal alternative of Lemma 5.3.
3. Construct the §7 phantom-event map π and program order from a derivation.
   Internal fulfillment in Lemma 5.3 needs witnesses in both inverse images
   and exclusion of intervening tautologically enabled blockers. The
   [§7 extraction guide](pwt-extraction.md) checks projection of a supplied
   presentation and isolates the missing uniform-witness condition.
   The disjunction for complete MCA2 denotations remains open.

## Reproduce

```sh
lake build --wfail +Silmaril.Semantics.PwT.Fulfillment.Thms \
  +Silmaril.Semantics.PwT.Fulfillment.Composition.Thms \
  +Silmaril.Proofs.Semantics.PwT.Fulfillment.Composition.Examples \
  +Silmaril.Semantics.PwT.Fulfillment.MCA2.Initialization.Thms \
  +Silmaril.Proofs.Semantics.PwT.Fulfillment.MCA2.Examples \
  +Silmaril.Machine.PwTTrace.Fulfillment.Thms +Silmaril.Cerberus.Bmc.PwTCell.Fulfillment.Thms \
  +Silmaril.Proofs.Semantics.PwT.Fulfillment.Examples +Silmaril.Proofs.Cerberus.Bmc.PwTCell.Fulfillment.Examples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.Fulfillment.Examples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.Fulfillment.Composition.Examples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.Fulfillment.MCA2.Examples
lake env leanchecker --fresh Silmaril.Proofs.Cerberus.Bmc.PwTCell.Fulfillment.Examples
```

[draft]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=16
[actions]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=8
[fig1]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=11
[mca2]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=17
[src]: https://github.com/weakmemory/pwt/tree/db71212434a3d661a882c150458b4337ed68589e/src
[action]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Action.v#L62-L64
[model]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Pomset.v
[rules]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v
