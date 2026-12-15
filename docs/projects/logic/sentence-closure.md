# Building sentences over an institution

Start with [`Silmaril.Logic.Institution.SentenceClosure.Basic`][basic].
For an institution `A` and signature `S`, write `R = A.I.obj S`.
A syntax `F : Syntax` replaces `R.Sen` by `F.Form R.Sen`. In `F.room R`,
model `M` evaluates formulas by `F.eval (R.Sat M)`. The lift `F.inst A`
keeps signatures, model categories and reducts. Renaming acts on atoms by
`F.map`. In `F.comp G`, `F` is the inner layer and `G` the outer one.

## Choose a representation

Names below are in `Silmaril.Logic.Institution.SentenceClosure` unless
qualified. Use `ofFragment` and `ofTranslation` for the size-preserving
APIs in `Silmaril.Logic.Fragments` (abbreviated `Fragments`).

| Sentences | Entry points | What the syntax retains |
| --- | --- | --- |
| Finite conjunction or disjunction | [`Fragments.conjunctions`, `Fragments.disjunctions`][lists], [`Fragments.finsetConjunctions`, `Fragments.finsetDisjunctions`][finite] | Lists keep order and repetitions. Finsets keep membership. Bundled finset images use classical decidable equality. |
| Finite positive formulas | [`positiveSyntax`][formula] | `Fragments.Positive` has atoms, truth, falsehood and binary conjunction and disjunction. Any negation must come from the atoms. |
| Arbitrary conjunction or disjunction | [`setConjunctions`, `setDisjunctions`, `familyConjunctions`, `familyDisjunctions`][inf] | A set keeps membership. A `Family` stores an `Index` and a `get` function, so occurrences can repeat. |
| Mixed infinitary formulas | [`tree`][tree] | A well-founded `Tree` has atoms and `.all` / `.any` nodes, each with its own index type. |

For atoms in `Type u`, sets stay in `Type u`. Storing an **index type**
in `Type i` puts families and trees in `Type (max u (i+1))`. Even a
single well-founded tree can have unbounded finite branch lengths.

## Truth, entailment and syntax

- **Entailment.** A comparison `c : Comparison F G` commutes with renaming
  by equality and gives truth equivalence at every valuation. For `t = c.translate`,
  `c.entails_iff` gives Γ ⊨ p in `F.room R` iff `t '' Γ` ⊨ `t p` in
  `G.room R`, for arbitrary Γ, including ∅. Collisions are harmless here.
  For a fixed room, `Syntax.entails_iff_of_sat` needs only modelwise truth
  equivalence. This covers [finset readback][room-finite] via `Finset.toList`.
- **Syntactic injectivity.** For [`listFamilyConjunction`,
  `listFamilyDisjunction` and `positiveTree`][emb], equality of outputs
  implies equality of inputs (`Family.ofList_injective`, `Tree.ofPositive_injective`).
  `Family.map_ofList` also allows a change of atom universe.
  `conjunctionRange` and `disjunctionRange` forget positions. Surjective
  reindexing preserves the range and both truth readings.
- **Semantic equality.** In `sentencePreorder R`, p ≤ q means {p} ⊨ q.
  [`sameSat_iff_entails` and `sameSat_iff_quotient_eq`][semantic]
  identify agreement in all models of R with mutual entailment and with
  equality in the antisymmetrization of this preorder. The syntax can
  differ (`truth_conj_truth`). This room-specific equivalence need not
  survive arbitrary substitution.
- **Meets and joins.** `isGLB_of_forall` and `isLUB_of_exists` require
  a sentence representing universal or existential truth over the family,
  respectively. A base room need not contain such a sentence. In a tree room
  `.all` and `.any` supply them for the allowed indices, including the
  empty meet (true) and empty join (false).

## Substitution and flattening

[`SyntaxMonad`][monad] requires both unit laws and associativity as
**equalities of syntax**. Its `.types`, `.rooms` and `.coIns` give monads
on types, rooms and institutions with comorphisms. Use `positiveSyntaxMonad`
for finite substitution (`positiveUnit`, `positiveMul` on institutions)
and [`treeSyntaxMonad`][tree-monad] for grafting at fixed `i` on atoms
in `Type (max u (i+1))`. `positiveTreeMonadHom` relates their type monads.

The [homogeneous monads][homogeneous] use singleton and flattening. Choose
`listConjunctionSyntaxMonad`, `finsetConjunctionSyntaxMonad`,
`setConjunctionSyntaxMonad` or their disjunction counterparts.
`listFinsetMonadHom` and `finsetSetMonadHom` work for both readings on
types. Raw families have weaker laws. `Family.flatten_assoc` reindexes
dependent pairs and the singleton laws compare ranges.

When importing both APIs, qualify the list translations as
`Fragments.flattenConjunction` and `Fragments.flattenDisjunction`.
Inside `SentenceClosure`, the bare names refer to family comparisons.

## Positive normal forms

Conjunctive normal form (CNF) requires a true atom in every clause.
Disjunctive normal form (DNF) requires a term with every atom true.
With no rows CNF is true and DNF false. An empty row forces CNF false and
DNF true.

- [Ordered lists][nf]. `Fragments.Positive.toCNF` and `.toDNF` distribute
  without simplification and can grow exponentially. Reading a list form
  with `Fragments.CNF.toPositive` or `Fragments.DNF.toPositive` and
  normalizing back recovers the exact nested list.
  Starting from a formula recovers its truth but can change its tree.
  `Fragments.cnfFinset` and `Fragments.dnfFinset` forget order and
  repetitions at both levels.
- [Indexed forms][comparisons]. In `InfinitaryNormalForm`, `treeCNF` and
  `treeDNF` normalize, `cnfTree` and `dnfTree` realize, and `cnfDNF`
  and `dnfCNF` switch readings by distribution. `finiteCNF` and
  `finiteDNF` embed both lists by position (`ofLists_injective`).
  Normalizing before or after embedding a positive formula agrees in
  evaluation. The two routes can produce different index types.
- [Sets of sets][sets]. `finsetCNFToSet`, `finsetDNFToSet`,
  `indexedCNFToSet` and `indexedDNFToSet` target `setCNF` or `setDNF`.
  On nested lists, indexing then taking ranges agrees exactly with
  converting both levels to finsets then sets (`SetNormalForm.ofIndexed_ofLists`).
  `setToIndexed` uses membership subtypes lifted to `Type (max u i)`.
  Taking ranges recovers the sets exactly. Enumeration preserves and
  reflects entailment, but need not recover the original positions or
  commute with renaming by equality.

[`InfinitaryNormalForm.distribute`][product] takes the **full dependent product**
`(a : x.Index) → (x.get a).Index` of row positions. No rows give one
empty selection. An empty row gives none. The construction selects no
preferred witness. The DNF truth proof uses classical choice and the CNF
proof also uses classical negation. Even [countably many binary
rows][binary] give uncountably many selections. There is no finite search
bound or compactness result reducing entailment to finite premises.

[Normalized substitution][laws] uses `cnfUnit`, `cnfFlatten`, `dnfUnit`
and `dnfFlatten`. The indexed versions in `InfinitaryNormalForm` use the
same atom level as `treeSyntaxMonad`. `Comparison.transport` realizes both
layers, substitutes, then normalizes. `Comparison.eval_left_unit`,
`.eval_right_unit` and `.eval_assoc` give equivalence at every valuation.
`cnfFlatten_not_assoc` exhibits two flattening orders that swap clauses.
`cnfFlatten_assoc_entails` gives mutual entailment in every room. These
laws alone supply neither a strict syntax monad nor a quotient monad.

## Transport between institutions

`c.coHom A` for a comparison uses identity model maps. If the output
universes differ, `c.aligned.coHom A` raises both with `ULift` to their
common maximum. The room-level `c.entails_iff` needs no such alignment.

`F.coIns` acts on a **base comorphism** `f` by `F.coHom f`, keeping its model reduct.
[`Corridor.entails_map`][room] gives preservation. For reflection,
`Corridor.entails_map_iff` suffices when every source model is a reduct
of a target model. `Syntax.modelExpansive_iff` says this surjectivity
condition is unchanged by lifting. Sentence injectivity alone gives no
such guarantee for general institutions.

In the [WHILE client][while], `WhileExample.transport_mutual_iff` says
that two opposite refinements after sequential inclusion and renaming
hold exactly when the reduct assigns equal observation sets to the two
programs. [Inclusion alone][programs] is model-expansive at each signature.
`WhileExample.collapse_guards` shows how renaming can make a comparison
valid by identifying two loops that a source model separates. These
[models](while-institution.md) are arbitrary assignments. Agreement with
an execution semantics and backend adequacy require separate proofs.

For [WHILE variable use][support], `SupportExample.exactNames p k xs`
requires all names in `xs` and excludes its complement. Under a name
map `g`, the probes use `g '' xs` and `g '' xsᶜ`. By
`SupportExample.sat_map_exactNames_iff`, the translated formula holds
iff `g ⁻¹' Y = xs`, where `Y` is the target name set for the renamed
program and property `k`. If `g` identifies a name in `xs` with one
outside it, no target model satisfies the formula. Names
outside the range are untested (`SupportExample.fresh_name`). In
[`Silmaril.Logic.WhileInstitution.Enriched.ofRuns`][runs], `.occurs`
measures structural support, with no claim of reachability or observed access.

## Use finite normalization

```lean
module
import Silmaril.Logic.Institution.SentenceClosure.Finite

open Silmaril.Logic.Fragments
open Silmaril.Logic.Institution Silmaril.Logic.Institution.SentenceClosure

example (a b c : UInt8) :
    (Positive.disj (.atom a) (.conj (.atom b) (.atom c))).toCNF =
      [[a, b], [a, c]] := rfl

universe u m n
example (R : Room.{u,m,n}) (Γ : Set (Positive R.Sen)) (p : Positive R.Sen) :
    (positiveSyntax.room R).Entails Γ p ↔
      ((ofFragment cnf).room R).Entails (Positive.toCNF '' Γ) p.toCNF :=
  (ofTranslation positiveCNF).entails_iff R Γ p
```

## Check these modules

From the repository root, build the headers, proofs and examples with
warnings treated as errors. Replay all imports together in a fresh kernel.

```bash
(
  set -euo pipefail
  d=$(mktemp -d)
  trap 'rm -rf "$d"' EXIT
  git ls-files 'Silmaril/*/SentenceClosure/*.lean' |
    sed 's/\.lean$//; s|/|.|g' > "$d/modules"
  test -s "$d/modules"
  make check CHECK_TARGETS="$(sed 's/^/+/' "$d/modules" | paste -sd ' ' -)"
  { echo module; sed 's/^/import /' "$d/modules"; } > "$d/ClosureClient.lean"
  # Append client declarations here to include them in the replay.
  lake env lean -DwarningAsError=true --root="$d" -o "$d/ClosureClient.olean" "$d/ClosureClient.lean"
  LEAN_PATH="$d" lake env leanchecker --fresh ClosureClient
)
```

[basic]: ../../../Silmaril/Logic/Institution/SentenceClosure/Basic.lean
[lists]: ../../../Silmaril/Logic/Fragments/Thms.lean
[finite]: ../../../Silmaril/Logic/Fragments/SentenceClosure/Finite.lean
[formula]: ../../../Silmaril/Logic/Institution/SentenceClosure/Formula.lean
[inf]: ../../../Silmaril/Logic/Institution/SentenceClosure/Infinitary.lean
[tree]: ../../../Silmaril/Logic/Institution/SentenceClosure/Tree.lean
[room-finite]: ../../../Silmaril/Logic/Institution/SentenceClosure/Finite.lean
[emb]: ../../../Silmaril/Logic/Institution/SentenceClosure/Embeddings.lean
[monad]: ../../../Silmaril/Logic/Institution/SentenceClosure/Monad.lean
[semantic]: ../../../Silmaril/Logic/Institution/SentenceClosure/SemanticLaws.lean
[tree-monad]: ../../../Silmaril/Logic/Institution/SentenceClosure/TreeMonad.lean
[homogeneous]: ../../../Silmaril/Logic/Institution/SentenceClosure/HomogeneousMonad.lean
[nf]: ../../../Silmaril/Logic/Fragments/SentenceClosure/NormalForm.lean
[comparisons]: ../../../Silmaril/Logic/Institution/SentenceClosure/InfinitaryNormalForm/Comparisons.lean
[sets]: ../../../Silmaril/Logic/Institution/SentenceClosure/SetNormalForm.lean
[laws]: ../../../Silmaril/Logic/Institution/SentenceClosure/NormalFormLaws.lean
[product]: ../../../Silmaril/Logic/Institution/SentenceClosure/InfinitaryNormalForm/Defs.lean
[binary]: ../../../Silmaril/Logic/Institution/SentenceClosure/InfinitaryNormalForm/Examples.lean
[room]: ../../../Silmaril/Logic/Institution/Room.lean
[while]: ../../../Silmaril/Logic/Institution/SentenceClosure/WhileExample.lean
[programs]: ../../../Silmaril/Logic/WhileInstitution/Programs/Thms.lean
[support]: ../../../Silmaril/Logic/Institution/SentenceClosure/SupportExample.lean
[runs]: ../../../Silmaril/Logic/WhileInstitution/Enriched/Executions/Defs.lean
