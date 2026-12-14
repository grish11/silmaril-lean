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

There is no finiteness, countability, scheduling or store-consistency
assumption on these tests. Isomorphism closure alone gives no execution
adequacy or equivalence between backends. The
[SPARC and PwT assignment comparison](pwt-sparc-assignments.md) illustrates
why the observation model matters.

## Check

```sh
make check CHECK_TARGETS=+Silmaril.Logic.WhileInstitution.Pomsets.Thms
lake env leanchecker --fresh Silmaril.Logic.WhileInstitution.Pomsets.Thms
```
