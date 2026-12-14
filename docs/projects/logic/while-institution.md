# Comparing sequential and parallel WHILE programs

Import [`Silmaril.Logic.WhileInstitution.Thms`](../../../Silmaril/Logic/WhileInstitution/Thms.lean).
The [definitions](../../../Silmaril/Logic/WhileInstitution/Defs.lean) take a program
functor `P : Sign ⥤ Type w`. Its objects are types of programs and its maps
rename programs. The syntax provider proves identity and composition. No
particular WHILE syntax, execution relation or scheduler is built in.

## Choose a model

`Model P O S` is `P.obj S → Set O`, with a fixed observation type `O`.
For example, a model may return the set of possible final `UInt8` values at a
chosen location. The [observational sentences](../../../Silmaril/Logic/Institution/Observational/Sentence.lean)
have the following meanings in a model `M`.

| Sentence | Satisfaction |
| --- | --- |
| `.le impl spec` | `M impl ⊆ M spec` |
| `.eq a b` | `M a = M b`, equivalently both refinements by `eq_iff_mutual_le` |

`plain P O` gives the [plain presentation](../../../Silmaril/Logic/Inst/Builders/Core/Defs.lean)
and `inst P O` gives its institution with discrete model categories. Along a
signature map `σ`, both programs are renamed by `P.map σ`. The reduct of a
target assignment `N` evaluates `p` as `N (P.map σ p)`. These operations
satisfy the institution laws for arbitrary assignments.

## Change program functors

For a signature functor `Φ : Sign ⥤ Sign'` and a natural translation
`encode : P ⟶ Φ ⋙ Q`, use `comorphism O Φ encode`. Its sentence map applies
`encode.app S` to both sides and its model map precomposes with that function.
Naturality says that translating commutes with renaming. A partial decoder
needs a domain on which the translation is total and renaming stays in that
domain. For a single program map, `holds_map` needs no naturality.

An injective translation lets every source assignment extend to a target
assignment, using the empty set outside the image. Hence the comorphism
[reflects semantic consequence](../../../Silmaril/Logic/Institution/Faithful.lean)
for arbitrary premises. With `Nonempty O`, `faithful_iff_injective` also gives
the converse. A collision would make the translated equation valid while
a source model could distinguish the programs. With empty `O`, every
comparison holds regardless of collisions.

For a particular pair of models, pointwise agreement after translation
suffices to preserve and reflect their comparisons. The two examples below
use the same sequential inclusion with independent hypotheses.

```lean
module
import Silmaril.Logic.WhileInstitution.Thms

open CategoryTheory Silmaril.Logic.WhileInstitution
open Silmaril.Logic.Institution.Observational (Sentence)

variable {Sign : Type*} [Category Sign] {Seq Par : Sign ⥤ Type}
  (incl : Seq ⟶ Par) (O : Type)

example (h : ∀ S, Function.Injective (incl.app S)) :
    (comorphism O (𝟭 Sign) (Q := Par) incl).Faithful :=
  faithful_of_injective O (𝟭 Sign) (Q := Par) incl h

example (S : Sign) (M : Model Seq O S) (N : Model Par O S)
    (agreement : ∀ p, N (incl.app S p) = M p) (impl spec : Seq.obj S) :
    (inst Par O).Sat (S := S) N (.le (incl.app S impl) (incl.app S spec)) ↔
      (inst Seq O).Sat (S := S) M (.le impl spec) :=
  holds_map_of_agreement (incl.app S) M N agreement (.le impl spec)
```

## Denotations and contexts

For `run c p` the outcomes of testing `p` in context `c`, use
`contextual run` with observation type `C × O`. Its outcomes retain the context.
`contextual_le_iff` and `contextual_eq_iff` compare the outcome sets in each
context separately. Taking their union over contexts can hide differences.

If `run c p = test c (denote p)`, then `contextual_eq_of_denote_eq` takes
denotational equality to contextual equality. For the converse,
`contextual_eq_iff_of_separates` asks that the tests distinguish distinct
denotations of programs. The instance must justify this hypothesis for its
chosen contexts, including any parallel contexts.

The institution places no finiteness condition on outcomes or sets. A model
recording only finite terminating runs can give two programs the same empty
set without distinguishing deadlock from divergence. Infinite executions,
fairness and adequacy require their own semantics and proofs. The
[SPARC TSO and PwT assignment comparison](pwt-sparc-assignments.md)
illustrates why backend models must stay separate even with shared syntax.

## Check the development

The [regressions](../../../Silmaril/Proofs/Logic/WhileInstitution/Examples.lean)
check an injective natural encoding with a target model that forgets byte
values, strict refinement, and two programs distinguished by retaining contexts.

```sh
make check CHECK_TARGETS='+Silmaril.Proofs.Logic.WhileInstitution.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.Examples
```
