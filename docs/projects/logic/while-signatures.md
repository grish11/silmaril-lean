# Choosing a signature for WHILE comparisons

Keep identifiers fixed when every signature uses the same names with the
same spelling. Vary them when a translation changes names, adds locations
or moves a program into another context. Either choice works with
sequential and parallel [comparison institutions][programs].

The [signature definitions][defs] take two functors out of one category
`Sign`. At a signature `S`, `I.obj S` is the identifier type and
`X.obj S` is the type of **complete extension leaves**, including any
operands. The common value type `V` is a separate parameter.

| Choice | Identifier functor `I` | Extension functor `X` |
| --- | --- | --- |
| Fixed abstract names `ι` | `fixed Sign ι` | Any functor on `Sign` |
| Varying names, assignments only | Any identifier functor | Constant `Empty` |
| Varying names, a command taking one value expression | Any identifier functor | `values I V` |

`programs I V X` and `parallelPrograms I V X` specialize `seqPrograms`
and `parPrograms` with `atoms I V X` and `guards I V`. Apply `inst`
to either functor and an observation type. For example, take types of
operation symbols as signatures, with arbitrary functions between them.

```lean
module
import Silmaril.Logic.WhileInstitution.Signatures.Thms

open CategoryTheory Silmaril.Logic.WhileInstitution
open Silmaril.Logic.WhileInstitution.Signatures

abbrev names := fixed Type String
abbrev symbols := 𝟭 Type
abbrev sequential := inst (programs names UInt8 symbols) UInt8
abbrev parallel := inst (parallelPrograms names UInt8 symbols) UInt8

def inclusion : Silmaril.Inst.Comorphism sequential parallel :=
  includeSeqComorphism (atoms names UInt8 symbols) (guards names UInt8) UInt8

example : inclusion.Faithful :=
  includeSeq_faithful (atoms names UInt8 symbols) (guards names UInt8) UInt8
```

## What moves along a signature map

For `σ : S ⟶ T`, syntax moves forward. `I.map σ` renames assignment
targets and variable occurrences, including those inside guards. `X.map σ`
translates each entire extra leaf. Both maps must respect identity and
composition. A constant identifier functor acts by identity even if
`σ` changes operations. Choosing the same identifier type at every
object alone would still allow nonidentity renamings.

If a leaf contains a destination or a value expression, define its map
using `I.map σ` or `(values I V).map σ` on that field. The command
traversal cannot infer which parts of an opaque payload are names.
A support or freshness analysis needs its own account of those fields.

The [renaming laws][thms] give the action on whole trees. Both
`programs_map_injective_iff` and `parallelPrograms_map_injective_iff`
say that this action is injective **exactly when both alphabet maps
are injective**. The leaves `x := x` and `.extra a` detect collisions
even when `V` is empty. Use a category of embeddings on names if distinct
locations must remain distinct. Operation maps may still merge symbols.
The traversal preserves operand order, sequencing, bracketing and fork
positions. If the *names* carry an order used by a backend, require
order-preserving maps separately.

## Two worked changes

The [checked examples][examples] use `UInt8` for byte literals, operands
and observations.

* With fixed `String` names, an extension has type `K × UInt8`.
  The map from `Unit` to `Output` sends the sole symbol to `.send`.
  The assignment to `"x"` and the byte `7` stay put. The reverse map
  forgets the distinction between `.log` and `.send`, so its action
  on programs is noninjective.
* With varying names, two injections from `Bool` to `String` send
  `false, true` to `"x", "y"` in opposite orders. In a fork, the
  assignment target, the read in an addition, the read in a guard and
  the expression carried by the extra command all move. The target
  model reports `{7}` exactly when the left conditional has an assignment
  to `"x"` in its then branch. It reports `∅` for skip. Thus the
  claim that the fork refines skip fails with destination `"x"` and
  holds with destination `"y"`. This model inspects syntax.

## Satisfaction and the direction of translation

For either program functor `P`, a model over `T` assigns a set of
observations `N p` to each target program. A sentence moves forward
by mapping both programs. The reduct of `N` moves back to `S` by
`p ↦ N (P.map σ p)`. Equations compare sets for equality.
`.le impl spec` means that the implementation's set is a subset of the
specification's set. By `(plain P O).sat_map`, the translated sentence
holds in `N` iff the original holds in this reduct. The two injections
in the example give two different reducts of the same model.

This law needs no injectivity. The sequential inclusion `Cmd.toPar` is
itself injective at every signature, even in a category allowing
name collisions. Its comorphism preserves and reflects consequence
over **all** observation assignments. To use a separately chosen source
model `M`, [`holds_map_of_agreement`][comparison] asks for equality
`N (f p) = M p` on source programs for the chosen translation `f`.

Finite trees can describe unbounded loops. A model restricted to finite
terminating outcomes can lose distinctions involving divergence or
infinite traces. An adequacy theorem must name the executions and
observations it relates. No execution, scheduling or memory model is
selected here. The [SPARC TSO and PwT assignment comparison][gap]
illustrates why the choice matters. For the initialized copy at distinct
locations the TSO label pair is forced to `(7, 7)`, while the complete
PwT single-read filter with the observed dependency also admits `(9, 9)`.
Shared syntax gives no cross-backend equivalence.

## Names, scope and typed operations

The [expression grammar][expr] has a single variable sort with values
in `V` and Boolean guards. It has no binders. Renaming maps a name to
a name. Substituting an expression for a read would also need a rule
for assignment targets. A store on target names can be pulled back by
precomposition. Evaluation and update laws need a semantics. For example,
if distinct `x` and `y` map to one location, updating that location
changes both entries of the pulled-back store. With local
declarations or binders, index terms by scope and lift maps under binders
to avoid capture.

The constructors expose expression shape and operand positions.
`.bin`, `.rel` and `.conn` carry opaque binary Lean functions of fixed
types. Renaming preserves those functions. There is no general operator
tag, serialization or decision procedure for equality of arbitrary
functions. The byte-output example names extra **commands** and fixes
their argument type. It leaves the expression operators unchanged.

For named expression operators, use a term grammar indexed by sorts
with symbols classified by input sorts and result sort. A signature
map must preserve arities and transport those sorts consistently,
including the sorts of variables. If the value carriers vary, literals
and interpretations need corresponding transport. Supply the resulting
assignment and guard functors directly to `seqPrograms` and
`parPrograms`. Explicit symbols with decidable equality and codecs allow
structural comparison and serialization when the other leaves support
them. Static analyses can then distinguish operations by name.

## Checks

```sh
make check CHECK_TARGETS='+Silmaril.Logic.WhileInstitution.Signatures.Thms +Silmaril.Proofs.Logic.WhileInstitution.Signatures.Examples'
lake env leanchecker --fresh Silmaril.Proofs.Logic.WhileInstitution.Signatures.Examples
```

[defs]: ../../../Silmaril/Logic/WhileInstitution/Signatures/Defs.lean
[thms]: ../../../Silmaril/Logic/WhileInstitution/Signatures/Thms.lean
[examples]: ../../../Silmaril/Proofs/Logic/WhileInstitution/Signatures/Examples.lean
[programs]: ../../../Silmaril/Logic/WhileInstitution/Programs/Thms.lean
[comparison]: ../../../Silmaril/Logic/WhileInstitution/Thms.lean
[expr]: ../../../Silmaril/Semantics/While/Expressions/Defs.lean
[gap]: pwt-sparc-assignments.md
