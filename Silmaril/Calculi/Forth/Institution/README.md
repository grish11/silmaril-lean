# Forth programs and institutions

[Forth project](../../../../docs/projects/forth/README.md) ·
[Programs and models](Defs.lean) · [Institution laws](Thms.lean) ·
[Concrete language comparisons](Languages/Thms.lean) · [Examples](Languages/Examples.lean)

Use `Silmaril.Calculi.Forth.Institution` for the untyped language.
The category `Programs X` has one object, the stack interface. Its arrows
are actual lists of Forth words. Composition runs the left list first.
Empty code is the identity. The category has syntactic equality, so a
compiler can distinguish different programs with the same behavior.
`interpret` builds a functor from proofs for empty code and append.
`categories` acts on alphabet maps by the renaming functor `rename`.

## Signatures, models and observations

An [alphabet](../Maps/Defs.lean) distinguishes cells, dictionary names and
primitive opcodes. Its maps may identify symbols and translate literals.
A model has a concrete target and a map `names` from the public alphabet
into that target. The target can use additional names and primitives in
recursive dictionary entries. Reduct precomposes `names` and leaves the
entire target intact. In particular, it never needs to invert an opcode
map or reconstruct a dictionary in a smaller alphabet.

For a family of targets `sig : T → Alphabet`, supply an `Observation sig`
to obtain `B.institution`. Each model category is discrete. An equation
compares behavior sets for equality. A refinement `le f g` requires every
observation of `f` to occur for `g`. `Model.satisfaction` is the equivalence
between translating a sentence and reducing the model. The corresponding
functor law is `Model.semantics_reduct`. An arbitrary observation need
not respect concatenation. Check this separately before using observed
equality to quotient programs.

## Concrete dialects

`legacyInstitution` records each input stack together with the finite
outcome of [Forth.Eval](../Defs.lean), starting without return frames.
Success retains the whole stack, with its top at the head. Error retains
the fault tag. This interpreter has no external world. An infinite execution
contributes no pair. Step counts are invisible.

* `mem_lower_iff` characterizes the decoded behavior of a raw language by
  all finite budgets of its interpreter.
* `hide` compiles explicit primitives and branches to calls in the
  [named language](../Languages/Thms.lean). `hide_natural` commutes with
  renaming. `Model.sat_hidden_iff` transports equations and refinements,
  including those involving recursive definitions or faults.
* `Model.sat_retarget_iff` changes the concrete presentation along a strict
  map with a bijection on cells. Surjectivity covers all target inputs.
  Injectivity reflects equality and inclusion of outcomes. The name and
  opcode maps have neither restriction.
* `Model.sat_map_iff` works for other target languages too. Supply a code
  translation, an injective encoding of observations, and a proof that
  the target behavior of compiled code is exactly the encoded source set.

The examples interpret two public opcodes as the same stack operation.
They prove a copy equation on every input and transport it to dictionary
calls. Copy followed by pop fails to refine the empty program because
copy faults on the empty stack.

## Interpreting effects

[Functors](Semantics/Defs.lean) · [Factorization laws](Semantics/Factorization.lean) ·
[Execution and composition](Semantics/Thms.lean)

* `monadicSemantics X test handler call` interprets a block given the
  meanings of calls. It needs only a lawful monad.
* `elgotSemantics X rules handler` interprets a recursive dictionary using
  the complete Elgot monad's chosen iteration. `elgot_eq_monadic` identifies
  the two functors when calls use that recursive solution.
* `treeSemantics X rules` leaves primitive requests open.
  `treeSemantics_fold` recovers the Elgot functor, even on infinite
  executions. `elgotSemantics_map` changes effects by a monad morphism
  preserving iteration.
* `relationalSemantics X rules spec` takes the support of the powerset
  interpretation. `treeSemantics_observed` recovers it by following permitted
  replies in the open tree. For another target, `elgotSemantics_observed`
  requires an iteration morphism to the powerset monad agreeing on requests.

Each arrow acts on a whole reply. An input of the form `ok store` runs
the block. An error input is returned unchanged without consulting a
handler. This makes ordinary Kleisli and relational composition propagate
faults, including the faulting stack and world. The model-level versions
`M.elgotFunctor`, `M.treeFunctor` and `M.finiteFunctor` first realize public
names. `Model.finite_append` splits and joins actual finite executions
through a success store or an earlier fault. It uses
[sequencing and adequacy](../Denotation/README.md) for the
[independent transition rules](../Effects/Spec.lean).

## Choosing an observation

[Systems and projections](Observed/Defs.lean) · [Legacy model lift](Observed/Thms.lean) ·
[Open and path observations](Open/Defs.lean) · [Comparison theorems](Open/Thms.lean)

A `System` supplies an alphabet, a world type, dictionary and flag rules,
and a primitive relation. Responses may be absent or nondeterministic.
All the institutions below have the same signatures, sentences and
discrete system models. They differ in what a sentence compares.

| Institution | What is compared |
| --- | --- |
| `openInstitution` | On every input, all finite traces of the weak tree, including pending requests, exchanges with their actual replies and returned values. The primitive relation is ignored. |
| `pathInstitution` | For each input store, all finite terminal replies and separate indicators for a reachable blocked state and an infinite path. These possibilities can coexist. |
| `finiteInstitution` | All pairs of input store and finite terminal reply. A blocked or infinite path contributes no pair. |
| `stackOnly.institution` | Input stack and success stack or error tag. The initial world is existentially quantified. |

`treeFinite_eq`, `setFinite_eq` and `treePaths_eq` identify observations of
the denotations with the respective operational assignments. Hence the
corresponding institutions and their satisfaction predicates agree.
`liftInstitution` maps original models into the stack-only institution
with a trivial world, preserving and reflecting satisfaction.

`Model.open_eq_iff` and `Model.finite_eq_iff` characterize equality of the
respective functor arrows. Both equations and refinements compose at
these two levels. Open equality implies path equality and holds in
every lawful complete Elgot interpretation. The converse quantifies
over a universe containing the request monad itself. Open refinement
preserves finite returns and possible blocking. It need not preserve
silent divergence, whose only trace is the empty prefix.

Use `B.project view` to restrict inputs or decode outputs, for example
at a compiler boundary. `Model.sat_project` carries either kind of
sentence forward. Information loss can prevent reflection.

The [effectful examples](Open/Examples.lean) inline a recursive call
after changing dictionary names and opcodes. The result can succeed,
fault with a changed world, block or diverge on the same input. A
second interpretation makes the primitive return its input. It then
satisfies the finite equation with empty code, while the open tree
still exposes a request.

## Programs modulo a dialect's laws

[Specifications](Specification/Defs.lean) · [Refinement order](Specification/Order.lean) ·
[Induced functors](Specification/Thms.lean) · [Examples](Specification/Examples.lean)

Use `P : Specification finite` or `P : Specification openTraces` when a
compiler should identify programs related by the laws of a dialect.
This is the existing institutional [Spec](../../../Logic/Institution/Theory.lean)
category. Its objects give an alphabet and a set of equations and
refinements. Its maps send each assumption to a semantic consequence of
the target. The empty set of assumptions admits every model.

* `P.ofCode ws` is the arrow of `P.CodeCategory` represented by the code.
  Every arrow has a representative. By `P.project_eq_iff`, arrows are
  equal exactly when all models satisfying the assumptions satisfy the
  equation. `P.refines_ofCode_iff` gives the analogous criterion for the
  partial order `P.refinementOrder`. Composition is monotone in both arguments.
* `Specification.categories` sends specifications to these program
  categories. `Specification.change` translates quotient arrows along a
  specification map and preserves refinement.
* `P.relations M h` interprets the finite quotient in relations.
  `P.interpret M h handler` interprets the open quotient with any lawful
  Elgot handler. Here `h : P.Accepts M` proves the dialect's assumptions.
  Both constructions commute with reduct. The family of relational
  interpretations or of open request interpretations jointly reflects
  its respective refinement order.
* For other observations, the quotient uses the **congruence generated**
  by entailed equations. Exact reflection of entailment requires a proof
  of congruence. For another compiler or semantics use `P.lift` with a
  proof that the functor respects all entailed equations.

If no model satisfies the assumptions, every sentence follows and all
arrows coincide. The examples exhibit models of both dialects. One
resolves opcode aliases into a single request that remains distinguishable
from empty code. In the other, a guard strictly refines empty code because
a model may refuse to answer.

## Check

```sh
make check CHECK_TARGETS="+Silmaril.Calculi.Forth.Institution.Languages.Examples +Silmaril.Calculi.Forth.Institution.Specification.Examples"
lake env leanchecker --fresh Silmaril.Calculi.Forth.Institution.Languages.Examples
lake env leanchecker --fresh Silmaril.Calculi.Forth.Institution.Specification.Examples
```
