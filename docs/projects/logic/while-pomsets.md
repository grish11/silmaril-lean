# Comparing WHILE programs by pomset observations

Given a raw language `D p` for each program, choose what counts as the same
outcome before comparing two programs.

| Model used by `Sentence.Holds` | `.le p q` | `.eq p q` |
| --- | --- | --- |
| `D` | Every concrete pomset in `D p` belongs to `D q`. | The raw sets are equal. |
| `observe D` | Each member of `D p` has an isomorphic witness in `D q`. | Witnesses exist in both directions. |

Isomorphism is a bijection of occurrences preserving labels and preserving
and reflecting the strict order. It keeps multiplicity and incomparability.
The inclusion in `.le` is between languages. It does not add order edges to
an individual pomset.

## Connection to the pomset institution

The [adapter](../../../Silmaril/Logic/WhileInstitution/Pomsets/Defs.lean) uses
the existing [pomset behaviour institution](../../../Silmaril/Logic/Pomset/Thms.lean).
A positive test belongs to `observe D p` precisely when the raw outcomes
entail it there (`mem_observe_iff`). The [comparison theorems](../../../Silmaril/Logic/WhileInstitution/Pomsets/Thms.lean)
`holds_le_iff` and `holds_eq_iff` give the witness conditions in the table.
Raw comparisons imply observed comparisons (`holds_of_raw`). For an assignment
of already closed behaviours, `observe_closed` gives equality of the two
models. In general, isomorphic witnesses can have different concrete representations.

## Changing labels

`relabel f D` takes the direct image of the raw language of each program.
Closing the result agrees with applying `Pomset.image f` to the generated
behaviour (`observe_relabel`). This preserves both comparisons for every
label map (`holds_relabel`). When the map is injective, the pomset reduct
recovers the source behaviour, so `holds_relabel_iff` also reflects both
comparisons.

The hypothesis matters. For any distinct labels with the same image,
`collision` constructs one-event languages that become equal even though
source inclusion fails. These laws change the observations of a fixed
program interpretation. A separately supplied target interpretation requires
an agreement proof.

## Models of the shared WHILE syntax

The [fold adapter](../../../Silmaril/Logic/WhileInstitution/Pomsets/Fold/Defs.lean)
takes a skip language, an atom interpretation and a guard interpretation
indexed by the Boolean result. It uses the shared
[WHILE pomset fold](../../../Silmaril/Semantics/Pomset/While/Shared/Defs.lean).
Use `sequential` and `parallel` directly for raw comparisons. `seqModel` and
`parModel` apply `observe` to the result of the entire fold.

The [fold theorems](../../../Silmaril/Logic/WhileInstitution/Pomsets/Fold/Thms.lean)
describe three different changes.

* **Include sequential syntax.** With the same handlers, `holds_raw_toPar` and
  `holds_toPar` transfer either sentence in both directions. `includeSeq_mod`
  identifies the concrete reduct under the
  [inclusion comorphism](../../../Silmaril/Logic/WhileInstitution/Programs/Thms.lean).
* **Rename atoms and guards.** For a signature arrow, `seqModel_reduct` and
  `parModel_reduct` precompose the target atom and guard handlers with their
  respective maps. The observation labels stay fixed. There is no injectivity
  requirement for these reduct identities.
* **Include and change outcome labels.** `sat_includeSeq_relabel_iff` compares
  satisfaction in the sequential institution with satisfaction in the parallel
  institution after injective relabelling of the fold's outcomes. For a
  different target semantics, use
  [`holds_map_of_agreement`](../../../Silmaril/Logic/WhileInstitution/Thms.lean)
  with a proof of pointwise observation agreement on translated programs.
  Faithfulness over arbitrary models alone does not supply this proof.

`par_comm` proves the observed equation between the two orientations of a
fork. The [checked examples](../../../Silmaril/Proofs/Logic/WhileInstitution/Pomsets/Examples.lean)
use one-event atoms labelled by `UInt8`. Swapping 7 and 9 between fork
branches changes the raw label of the left occurrence, so raw inclusion
fails. Swapping the occurrences gives the isomorphism. Collapsing the
two byte labels even makes the *individual atoms* observationally equal.

## Unbuffered program order

For shared expressions and assignments with extension type `Empty`, the
[program-order specialization](../../../Silmaril/Logic/WhileInstitution/Pomsets/ProgramOrder/Thms.lean)
uses the existing unfenced SPARC translation. `holds_parallel_ppo_iff`
and `holds_sequential_ppo_iff` transfer observed comparisons to
`observe Cmd.ppo` along `toCmd` and `seqToCmd`, respectively. The
[raw language identities](../../../Silmaril/Semantics/SparcTso/WhilePO/Shared/Thms.lean)
supply agreement for all programs in these signatures. The last checked
example transfers fork symmetry for arbitrary branches over `String`
locations and `UInt8` values. No independence of the two branches is
assumed.

## Loops and execution

The [guarded language operations](../systems/pomset-while-sc.md) use the
unbuffered program-order construction of
[Kavanagh and Brookes, §3.2](https://arxiv.org/abs/1711.00931v4).
Sequencing chooses both operands even when an infinite left carrier
suppresses the right occurrences. Bounded loop unrollings can contain
infinite operands. An omega unrolling need not have infinitely many
occurrences without a progress hypothesis, such as a nonempty carrier
for every true guard outcome. The adapter observes all outcomes without
a finiteness filter. It adds no buffer, administrative steps, fairness or
termination test.

There is no finiteness, countability, scheduling or store-consistency
assumption on these tests. Isomorphism closure alone gives no execution
adequacy or equivalence between backends. The
[SPARC and PwT assignment comparison](pwt-sparc-assignments.md) illustrates
why the observation model matters.

## Check

The examples import the adapter, the core transport laws and the program-order specialization.

```sh
make check CHECK_TARGETS=+Silmaril.Proofs.Logic.WhileInstitution.Pomsets.Examples
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.Pomsets.Examples
```
