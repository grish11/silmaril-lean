# Compare WHILE programs by their SPARC TSO buffers

This model asks whether two commands admit the same labeled pomsets and
output queues for **every input queue**. A refinement asks for a match for
each result of the left command. The [comparison theorems][laws] recover
the backend's [`SetSim` and `CmdEquiv`][source-laws] exactly.

## Which programs translate?

Import [`Silmaril.Semantics.While.SparcTso.Syntax.Defs`][syntax] for the
conversion alone. In `Silmaril.Semantics.While.SparcTso`, `toCmd` and
`fromCmd` convert between `While.PProgram ι V Empty` and
`SparcTso.Cmd ι V`. Operators are carried as functions. No evaluation,
reassociation, loop unrolling or flattening of nested forks occurs.
`seqToCmd` first includes the sequential tree using `Cmd.toPar`.
Fences and extra command atoms are outside this language.

The [syntax laws][syntax-laws] package both inverses as `cmdEquiv`.
They prove injectivity of the sequential translation and commutation with
location renaming. The [quotation check][syntax-examples] uses `UInt8`
for concrete bytes. The value type is a parameter, so the syntax conversion
also keeps integer programs over `Int` unchanged in value type.

## Signatures, models and satisfaction

Import [`Silmaril.Logic.WhileInstitution.SparcTso.Thms`][laws].
An identifier functor `I` supplies the location type at each signature.
The [comorphisms][defs] use `I` on signatures and translate both operands
of `.eq` and `.le`. The backend program functor `commands V` acts by
`Cmd.rename`. Both institutions have discrete categories of observation
assignments. For a target assignment `M`, the parallel restriction is
`M ∘ toCmd` and the sequential restriction is `M ∘ seqToCmd`.

* `par_satisfaction` and `seq_satisfaction` identify truth of a translated
  sentence with truth in the restricted model. `seq_restrict` factors the
  latter restriction through sequential inclusion.
* `par_faithful` and `seq_faithful` reflect consequence over **all**
  assignments, from a pointwise bijection and injection respectively.
  These results alone say nothing about whether one physical model
  distinguishes two programs.
* `bound b` renames locations into a fixed physical world before evaluating.
  `bound_reduct`, `par_observe_map` and `seq_observe_map` show that
  translating along `f` and then using `b` gives the same observations
  as using `b ∘ I.map f`. This permits aliasing. It does not assert that
  merging locations preserves the behavior of a program at its old binding.

## Starting with a SPARC comparison

Take `I = 𝟭 (Type i)` so the signatures on both sides are location types.
`fromSparcComorphism V O` translates each operand with `fromCmd` and
pulls a parallel model `N` back to `N ∘ fromCmd`. Its sentence map is
injective (`fromSparc_sen_injective`) and it reflects consequence
(`fromSparc_faithful`). The laws `par_fromSparc_sen`, `fromSparc_par_sen`,
`par_fromSparc_mod` and `fromSparc_par_mod` give both round trips.
`fromSparc_satisfaction` transports a SPARC comparison with its model.
The [byte example][examples] uses `buffered` and recovers `CmdEquiv`.
These laws compare models at the same locations.

For any identifier functor and signature, `par_mod_bijective` shows that
parallel restriction retains the entire SPARC model. Sequential restriction
loses the results of forks. For nonempty `O`, compare a model with no
outcomes anywhere to one admitting every observation just at `skip ∥ skip`.
No sequential tree translates to that fork. The restrictions agree but the
models differ (`seq_mod_not_injective`). These are arbitrary comparison
models. If `O` is empty there is only one assignment.

## Buffered observations

A triple `(L, Q, K)` belongs to `buffered c` if some `(P, K) ∈ c.pt L`
has a label-preserving order isomorphism to `Q`. Retaining both queues
prevents matching results across different inputs or hiding an outstanding
write. `bound_id` recovers this model at the identity binding.

```lean
module
import Silmaril.Logic.WhileInstitution.SparcTso.Thms

open Silmaril.Semantics.SparcTso
open Silmaril.Logic.WhileInstitution.SparcTso
open Silmaril.Logic.Institution.Observational (Sentence)

example (c d : Cmd String UInt8) :
    Sentence.Holds buffered (.eq c d) ↔ CmdEquiv c d :=
  buffered_eq_iff c d
```

For shared trees use `par_buffered_eq_iff` or `seq_buffered_eq_iff`.
Their `le_iff` counterparts recover pointwise `SetSim`. The [regressions][examples]
check fork commutation, failure of skip deletion, and failure of refinement
from a store followed by skip to a fork of the same commands. Only the
sequence can leave the byte pending.

## Limits

* Isomorphism retains skip events. The weaker `CmdEquivSkip` also allows
  finite skip deletion. In this model two sequential skips differ from one.
* Pomsets may be infinite. With both queues empty, the model gives the isomorphism closure of `ptso` before
  execution filtering. A fork can admit an infinite buffered pomset even
  though a top-level fork permits at most one phase in `chainsFrom`.
  The unforked loop `while true do skip` has no finite `exec` endpoint
  and has an infinite phase chain from any finite initial state.
  [Single-phase correspondence and the sufficient stream rule][obs]
  do not identify all phase boundaries with loop iterations.
* `contextual_buffered_eq_iff` retains the test index and requires
  `CmdEquiv` in every supplied test. It gives no general congruence or
  full abstraction for an independently chosen family of contexts.
* There is no adequacy claim for a separate WHILE evaluator, axiomatic
  consistency, scheduling, or PwT. The [initialized-copy example][gap]
  distinguishes complete PwT label tests with a dependency from SPARC
  program orders filtered by the TSO axioms.

## Source and checks

Kavanagh and Brookes, [*A Denotational Semantics for SPARC TSO*,
LMCS 15(2), 2019](https://doi.org/10.23638/LMCS-15(2:10)2019),
§§3.1, 3.3 and 3.3.1. The [backend guide][guide] records the artifact
hashes and the separate finite and phased execution definitions.

```sh
make check CHECK_TARGETS='+Silmaril.Semantics.While.SparcTso.Syntax.Thms +Silmaril.Proofs.Semantics.While.SparcTso.Syntax.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Semantics.While.SparcTso.Syntax.Examples
make check CHECK_TARGETS='+Silmaril.Logic.WhileInstitution.SparcTso.Thms +Silmaril.Proofs.Logic.WhileInstitution.SparcTso.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.SparcTso.Examples
```

[syntax]: ../../../Silmaril/Semantics/While/SparcTso/Syntax/Defs.lean
[syntax-laws]: ../../../Silmaril/Semantics/While/SparcTso/Syntax/Thms.lean
[syntax-examples]: ../../../Silmaril/Proofs/Semantics/While/SparcTso/Syntax/Examples.lean
[defs]: ../../../Silmaril/Logic/WhileInstitution/SparcTso/Defs.lean
[laws]: ../../../Silmaril/Logic/WhileInstitution/SparcTso/Thms.lean
[examples]: ../../../Silmaril/Proofs/Logic/WhileInstitution/SparcTso/Examples.lean
[source-laws]: ../../../Silmaril/Semantics/SparcTso/Laws/Defs.lean
[obs]: ../../../Silmaril/Semantics/SparcTso/Observation/Thms.lean
[guide]: ../systems/sparc-tso-while.md
[gap]: pwt-sparc-assignments.md
