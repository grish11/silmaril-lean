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
| Def. 5.2 | `Common` isolates the result clauses retained when M7c is removed. The local construction rules remain open. |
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

1. Combine P7/S7/I7 with the draft transformer and delay rules in a
   concurrent statement judgment. Resolve the rule printed I6a but
   described as sequential order. Coq delay tests differ.
2. Def. 5.2 retains exact restriction. The decomposition, `Common`
   restriction and coverage criterion work without M7c. The MCA1
   gluing interval uses M7c for global source uniqueness. For MCA2,
   track injectivity and P6a/b and S6a/b at each split. In particular,
   a shared pair cannot gain RF from just one arm of an IF
   ([p. 17, lines 819–824][mca2]). This alone cannot justify internal RF.
3. Construct the §7 phantom-event map π and program order from a derivation.
   Internal fulfillment in Lemma 5.3 needs witnesses in both inverse images
   and exclusion of intervening tautologically enabled blockers. The
   disjunction for complete MCA2 denotations and §7 extraction remain open.

## Reproduce

```sh
lake build --wfail +Silmaril.Semantics.PwT.Fulfillment.Thms \
  +Silmaril.Semantics.PwT.Fulfillment.Composition.Thms \
  +Silmaril.Proofs.Semantics.PwT.Fulfillment.Composition.Examples \
  +Silmaril.Machine.PwTTrace.Fulfillment.Thms +Silmaril.Cerberus.Bmc.PwTCell.Fulfillment.Thms \
  +Silmaril.Proofs.Semantics.PwT.Fulfillment.Examples +Silmaril.Proofs.Cerberus.Bmc.PwTCell.Fulfillment.Examples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.Fulfillment.Examples
lake env leanchecker --fresh Silmaril.Proofs.Semantics.PwT.Fulfillment.Composition.Examples
lake env leanchecker --fresh Silmaril.Proofs.Cerberus.Bmc.PwTCell.Fulfillment.Examples
```

[draft]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=16
[fig1]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=11
[mca2]: https://media.githubusercontent.com/media/weakmemory/pwt/db71212434a3d661a882c150458b4337ed68589e/paper.pdf#page=17
[src]: https://github.com/weakmemory/pwt/tree/db71212434a3d661a882c150458b4337ed68589e/src
[action]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Action.v#L62-L64
[model]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Pomset.v
[rules]: https://github.com/weakmemory/pwt/blob/db71212434a3d661a882c150458b4337ed68589e/src/Semantics.v
