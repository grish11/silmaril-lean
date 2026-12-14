# Comparing sequential and parallel WHILE programs

## Start here

Try the [Lean quotation examples and SPARC migration guide](../systems/while-quotation.md).
`while%[…]` and `pwhile%[…]` default to sequential and parallel trees over
`String` names and `UInt8` values. The expected type selects the target.

| To work with | Read |
| --- | --- |
| Program structure and renaming | [Shared syntax](../../../Silmaril/Semantics/While/Syntax/Thms.lean), [expressions](../while-expressions.md), [fixed or varying names and extension commands](while-signatures.md) |
| Equations and refinement | [Choose a model](#choose-a-model), then [include sequential programs in parallel WHILE](../../../Silmaril/Logic/WhileInstitution/Programs/Thms.lean) |
| Name queries and races | [Enriched models of admitted runs](while-enriched.md#models-of-admitted-runs), [static support and fork coverage](while-support.md#relating-warnings-to-executions), [effects and pomset races](while-effects.md) |

Equal outcomes can hide [different fork warnings](while-support.md#mutual-refinement-can-change-support).
At a given name, no warning implies race freedom if recorded forks cover
the concurrent access pairs in every admitted run, even runs with no outcome.

### Which observations does a comparison use?

These adapters characterize **satisfaction in specific models**.
[Faithfulness](#change-program-functors) reflects consequence across all models.

* [WHILE pomsets](while-pomsets.md) compare raw languages or match outcomes
  up to labeled order isomorphism. The shared fold includes bounded and
  omega unrollings. Its [SPARC specialization](while-pomsets.md#unbuffered-program-order)
  recovers unbuffered program order (`Cmd.ppo`).
* [WHILE → SPARC TSO](while-sparc-tso.md) translates unfenced trees without
  extension atoms. Refinement means `SetSim` for every input queue. Equations
  mean `CmdEquiv`. Outcomes retain output queues and possibly infinite pomsets.
  Finite execution endpoints and infinite phase chains have separate definitions.
* [Deep PwT → parallel WHILE](while-pwt.md) embeds queries. On successful
  decoding, comparisons use exactly `Deep.results` with each query’s filter.
  A rejected loop differs from a supported query with no results.
  Each event list is finite. The result set need not be.
* [Brookes completions](../../../Silmaril/Logic/WhileInstitution/Brookes/Thms.lean)
  record initial and final stores of finite contiguous runs.
  [Sequentially consistent runs](../../../Silmaril/X86/MemoryModel/PomsetRun/WhileSC/Institution/Thms.lean)
  retain the finite event list between the two heaps.

The separate [translation from pomset tests to WHILE](../../../Silmaril/Logic/WhileInstitution/PomsetTests/Thms.lean)
expresses membership of a possibly infinite pomset `P` as `skip ⊑ atom [P]`.
The atom names an isomorphism class. This logical probe reflects consequence
over arbitrary sets of `Unit` observations and supplies no execution of `P`.

## Choose a model

Import [`Silmaril.Logic.WhileInstitution.Thms`](../../../Silmaril/Logic/WhileInstitution/Thms.lean).
The [definitions](../../../Silmaril/Logic/WhileInstitution/Defs.lean) take a program
functor `P : Sign ⥤ Type w`. Its objects are types of programs and its maps
rename programs. The syntax provider proves identity and composition. No
particular WHILE syntax, execution relation or scheduler is built in.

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
from target to source for arbitrary premises and observation assignments.
With `Nonempty O`, `faithful_iff_injective` also gives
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
fairness and operational adequacy require separate proofs.

The [SPARC TSO and PwT label tests](pwt-sparc-assignments.md) separate the
backends on `x := 7; y := x` at distinct locations. TSO consistency forces
`(7, 7)`. Complete single-read PwT results with the read-to-write dependency
also admit `(9, 9)`. Shared syntax gives no cross-backend equivalence.

## Check the development

The [regressions](../../../Silmaril/Proofs/Logic/WhileInstitution/Examples.lean)
check an injective natural encoding with a target model that forgets byte
values, strict refinement, and two programs distinguished by retaining contexts.

```sh
make check CHECK_TARGETS='+Silmaril.Proofs.Logic.WhileInstitution.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.Examples
```
