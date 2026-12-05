# Alethe replay for constant-level TLA+ obligations

Start with an obligation from [`ProofFrontEnd.prepare`](tla-proof-front-end.md).

1. **Source reduction.** `TLA.Smt.admit` captures successful encoding of the
   obligation. `TLA.Smt.reduction model` uses `SoundReduction.ofList` to emit
   one backend obligation, the list of premises and the negated goal as
   `SE` trees. Backend validity is `Refutation.Unsat Resolution.Holds`.
   TLA+ supplies `valid_of_refutes` to prove the reduction for every data
   interpretation. [TLA+ encoder and reduction](../../Silmaril/Logic/Temporal/TLA/Smt/Thms.lean)
2. **Certificate production.** Render `Problem.smtlib` with the existing
   S-expression writer and pass those bytes to an external proof-producing
   cvc5. Save its Alethe output. The solver and the renderer supply data to
   replay.
3. **Checked theorem.** `Alethe.readProof` translates the external output
   into candidate indexed proof lines. `Alethe.finish` checks those lines on
   the backend obligation's own assertions. `Alethe.finish_unsat` yields
   backend validity, which `SoundReduction.certify` lifts to
   `obligation.Valid model`. The example quotes the translated lines so the
   kernel can reduce replay directly. [Generic Alethe checker](../../Silmaril/ProofFormats/Alethe/Thms.lean)
   · [Generic reduction API](verification-reductions.md)

The integration seam is the UNSAT proof for the emitted `List SE`.
A fixture can already combine `Alethe.finish_unsat` and `TLA.Smt.valid_of_refutes`
directly. With the generic reduction available, `certify` performs the same
composition for the generated family. Both routes use the same source,
solver input, trace and checked assertion list.

## Fragment and semantic bridge

The accepted formulas have binary conjunction and disjunction, negation,
Boolean literals, and equalities and disequalities between rigid constants,
natural numerals or Boolean literals. These are constructors of the lowered
`DataElab.Term`, with resolved declaration identities. Every preceding
module assumption, local `ASSUME … PROVE` hypothesis and the goal must be in
the fragment. Unsupported terms fail at the premise index or goal. Source
proof steps and citations are unrelated to this obligation-level check.

The encoder gives each distinct **ordered** operand pair one fresh Bool
symbol. Disequality negates the corresponding equality atom. It asserts
every premise and the negated goal. Under a source valuation, each atom
means equality of the two actual evaluated operands. The proof of
`valid_of_refutes` shows that the encoded formulas preserve truth in that
valuation. A derivation of the empty clause therefore closes the original
Lean obligation under its actual hypotheses. The Alethe check is the
repository's existing [propositional resolution checker](formal-rows.md#alethe-a-propositional-fragment-with-real-cvc5-proofs-silmarilproofformatsalethe).

The Boolean abstraction gives the solver independent atoms. Equality symmetry,
transitivity, numeral distinctness, arithmetic, sets, quantifiers, and
temporal or action terms are outside the checked rules. Some valid inputs
in this profile can yield a satisfiable abstraction or a solver trace
outside the supported Alethe rules. The repository's typed fixed-signature
and packaged UFLIA APIs give richer SMT semantics. Reusing this replay path
for those problems requires a proved semantic translation and a checker for
the additional theory rules. [SMT semantics and profiles](logic-smt.md)

## Typed rigid equality

The rigid equality checker takes fixed declarations and assertion trees.
Each equality compares two declared nullary symbols of the same
uninterpreted sort. Its denotation uses the typed UFLIA model and the
existing ground equality atoms. Alethe `not_symm` takes one unit
disequality and yields its reversal as a unit clause. Alethe `trans` takes
exactly two ordered positive unit equalities `a = b`, `b = c` and yields
exactly the unit equality `a = c`. The checker validates each declaration,
the common sort and the directed endpoints. Both rules take no arguments.

Intermediate clauses may also contain equalities between Boolean terms. The
backend semantics `eval` reads an equality with a declared-constant operand
as typed equality (false across sorts or with an undeclared operand), and an
equality between two Boolean operands, terms that are not declared
constants, as equivalence. On the assertion fragment this is the previous
denotation (`holds_eq`). With it the checker also accepts `trans` over three
Boolean terms, `refl` for `(= t t)`, and `cong` under `not`, `and`, `or` and
binary `=`, with exactly one unit premise `(= aᵢ bᵢ)` per argument in order;
`=` needs Boolean arguments or four constants of one sort. It also accepts
the tautologies `equiv_pos1` and `equiv_pos2` over Boolean operands,
`rare_rewrite` with the string `"eq-refl"` and a term `t`, concluding
`(= (= t t) true)`, and `evaluate` for closed terms over `true`, `false`,
`not`, `and` and `or`. Rules whose conclusions mention the literal `true`
or `false` as an equality operand reject when that literal is a declared
constant. `locallySound` proves every rule against `eval`; nothing is
trusted or skipped, and any other rule or RARE rewrite name is refused.

`finish_unsat` yields `Refutation.Unsat` over the declared SMT models, and `checker` packages it
for `SoundReduction.certifyChecked`. [Backend](../../Silmaril/Logic/Consequence/Resolution/RigidEquality/Thms.lean)
· [Alethe adapter](../../Silmaril/ProofFormats/Alethe/RigidEquality/Defs.lean)

`TLA.Smt.RigidEquality.admit` accepts constant-level obligations from
`ProofFrontEnd.prepare`. The encoder walks the lowered premises in order
(preceding module assumptions, then local hypotheses), then the goal. It
assigns `r0`, `r1`, and so on by first occurrence of each resolved
declaration identity. The table determines the declarations, each equality
operand, and the interpretation of each solver symbol. Admission requires
the exact result of encoding the obligation, including its identity table.
The assertions are the encoded premises followed by the negated goal.

The admitted lowered fragment consists of equality and disequality between
two nullary rigid constants with declared identities, `TRUE` and `FALSE`,
negation, and binary conjunction and disjunction. Equality operands must be
rigid constants even inside a connective. Numerals, Boolean operands of
equality, sets, functions, flexible variables, membership, implication,
equivalence, quantifiers, and other lowered term constructors are rejected.
In particular, a source form that lowers to a junction node is outside this
profile. All admitted operands are assigned the same uninterpreted sort
`U`, whose carrier is the TLA+ value type at Lean's `Type` universe.

`preserves_assertions` proves truth equivalence for every premise in order
and for the negated goal under the model induced by any TLA+ valuation.
`valid_of_refutes` and `SoundReduction.certifyChecked` transport the typed
refutation back to `Obligation.Valid`. Replay supports the propositional
rules and the equality rules above. Longer equality chains can use
successive binary steps. Uninterpreted function congruence, other RARE
rewrites, subproofs and arithmetic rules remain outside the checker.
[Encoder and soundness](../../Silmaril/Logic/Temporal/TLA/Smt/RigidEquality/Thms.lean)

The parsed `Symmetry.Swap` obligation regenerates the same disequality
reversal as `p4` using its emitted symbols. `Context.FromEither` exercises
the Boolean connectives with two named module assumptions and two local
hypotheses. The examples compare the emitted SMT-LIB forms with both pinned
inputs, read each trace against the emitted assertions, and kernel-check
the proof lines on those assertions. Regression checks cover source
renaming, removed hypotheses, and rejection of a reversed identity table
even when the emitted SMT assertion trees coincide.
[Examples](../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean)
· [Symmetry trace](../../tests/alethe/cvc5-1.4.2/tla-symmetry.alethe)
· [Context trace](../../tests/alethe/cvc5-1.4.2/tla-context.alethe)

`Transitivity.Chain` uses the module assumption `a = b` and the local
hypothesis `b = c` to prove `a = c`. The example reads the unchanged pinned
cvc5 trace and kernel-checks all of its 16 lines on the emitted assertions:
`equiv_pos2`, the rigid `trans` step `t1`, `refl`, `cong`, `rare_rewrite
"eq-refl"`, `evaluate`, Boolean `trans` and resolution down to the empty
clause. No line is selected, rewritten or supplied by the example. The
Alethe adapter reads proofs with `readData`, which keeps SMT-LIB string
literals apart from symbols. A string literal may only be a `:args`
element; the shared `readForms` used for SMT-LIB problems still rejects
quotes. Regressions cover a broken chain, extra arguments, swapped
premises, changed goals and hypotheses, the symbol `eq-refl` instead of the
string, an unknown rewrite name, a wrong rewrite argument, a string where a
term is expected, an unterminated string, wrong `equiv_pos2`, `refl` and
`evaluate` conclusions, reordered or missing `cong` premises, changed
resolution pivots and premises, and `trust`. With `--simplification=none`,
cvc5 instead emits a scoped transitivity lemma with `anchor`, `subproof`,
implication rules and reordering, which the reader still refuses.
[Example](../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean)
· [Pinned SMT-LIB forms](../../tests/alethe/cvc5-1.4.2/tla-transitivity.smt2)
· [Full cvc5 trace](../../tests/alethe/cvc5-1.4.2/tla-transitivity.alethe)

## Theory erasure to LRAT

The same admitted obligation can be closed without Alethe.
`(TLA.Smt.reduction model).comp Resolution.Erasure.reduction` emits one DIMACS
CNF for the encoded assertions. Each SMT atom `pᵢ` is one DIMACS variable, and
each connective node gets a Tseitin variable. Under a TLA+ valuation, the
induced assignment gives `pᵢ` the truth of its equality. It satisfies the CNF
whenever the premises hold and the goal fails. `SoundReduction.certifyChecked`
with `ATP.LRAT.checker` turns an accepted refutation into `Obligation.Valid`.

For `Disjunction.FromEither`, the CNF has 9 variables and 19 clauses. A
CaDiCaL 2.1.3 run on its DIMACS file supplied a 6-step LRAT refutation. The
kernel checks three things: the DIMACS fixture equals `Dimacs.write` of the
CNF it computes from the obligation, the refutation passes `LRAT.check` on that
CNF, and the composed reduction gives `fromEither`. The solver's verdict is not
used; an empty certificate is rejected.

The controls cover these cases:
- `C = 0` occurs three times and keeps one variable.
- Renaming one occurrence of `p2` apart gives a satisfiable abstraction that
  the certificate no longer refutes.
- A consistent renaming of the SMT atoms emits the same CNF, and so does a
  renaming of the TLA+ constants.
- The certificate is refused on these changed inputs and certificates:
  - a dropped goal clause
  - the obligation without its local hypothesis
  - a changed hint
  - a missing final step

`Transitivity.Chain` shows the limit of erasure. Its three equalities become
independent atoms. Making `a = b` and `b = c` true and `a = c` false satisfies
the erased CNF, so no certificate can refute it (`transitivity_no_certificate`).
The obligation is still valid through the typed rigid-equality path
(`RigidEquality.chain`). A satisfying assignment of the abstraction is not a
theory countermodel.
[Erasure](../../Silmaril/Logic/Consequence/Resolution/Erasure/Thms.lean)
· [Example](../../Silmaril/ProofFormats/TLA/Erasure/Examples.lean)
· [Fixtures and receipt](../../tests/erasure/cadical-2.1.3/receipt.json)

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Erasure.Examples
CADICAL=/path/to/cadical-rel-2.1.3/build/cadical scripts/erasure/check-fixtures.sh
```

## Typed integer obligations

`ProofFrontEnd.prepare` rejects `EXTENDS` and lowers with no primitives, and the
untyped erasure above reads `x < y` as an opaque atom. A separate, opt-in path
proves integer obligations. It does not change either of them.

1. **Source.** `Smt.Integer.Source.obligation` parses a module that extends only
   `Naturals` and `Integers`. It projects one `THEOREM … ASSUME … PROVE …`: each
   `NEW c \in S` becomes `CONSTANT c` and the hypothesis `c \in S`, and module
   `ASSUME`s before the theorem become hypotheses. The module is resolved
   against `IntegerSource.inputs`, the signatures attested against the pinned
   standard modules, and lowered by `IntegerSource.lowerState`. This stage is
   compiled code; the example quotes its output.
2. **Typing and encoding.** `Smt.Integer.encode` reads the typing context only
   from hypotheses of the exact form `c \in Int` (the pinned `Integers` member)
   or `c \in BOOLEAN`, by binding identity. It refuses untyped or wrongly typed
   constants, flexible variables, and every operator except the pinned `+`,
   binary `-`, `<`, `\leq`, `>` and `\geq`, integer `=`/`#`, and the Boolean
   connectives. The result is a ground UFLIA problem: the encoded non-domain
   hypotheses and the negated goal.
3. **Transport.** For one tagged-value `Policy`, `Obligation.Valid` says that every
   valuation satisfying the hypotheses satisfies the goal. Under the domain
   hypotheses, `eval_int` and `eval_bool` show that each admitted term has the
   tagged value of its encoding in `model`. `valid_of_unsat` follows for every
   policy. No unspecified arithmetic is used, because every admitted operation is
   applied to integers.
4. **Checking.** `Input.valid_of_lrat` composes `clausifiedReduction` with
   `DPLLT.Mixed.clausifiedReduction` and checks it with
   `Mixed.checker (Arith.checker leafKey)`. The kernel computes the direct
   Tseitin CNF, checks the Farkas certificates of the proposed lemmas over its
   atom table, and checks an LRAT refutation of the exact strengthened CNF.

The example `IntegralGap.Gap` is
`ASSUME NEW x \in Int, NEW y \in Int, NEW flag \in BOOLEAN, x < y \/ flag, y < x + 1 \/ flag PROVE flag`.
The lemma `¬(x < y) ∨ ¬(y < x + 1)` has Farkas weights `[1, 1]`, and one RUP step
refutes the strengthened CNF. `gap` holds in every policy. The controls are:

- The Boolean abstraction is satisfiable, so no LRAT proof is accepted
  without the lemma (`erased_rejects`). The lemma needs integrality.
- Altered weights and hints are rejected. `¬(x < y)` alone has no certificate.
- `y < x + 2` keeps the same CNF, but the lemma has no certificate
  (`widened_rejects`). `x <= y` rejects the weights. Dropping
  `y < x + 1 \/ flag` changes the CNF, and the refutation fails.
- These are refused by the encoder: `x \in Nat`, `x \in {0, 1}`, a look-alike
  `CONSTANT Int`, `flag` used as an integer, `*`, and the `<` application
  relabelled with the pinned identity of `\div`.

Limits: certificates are supplied, and no solver is run. The source projection
handles a single `ASSUME … PROVE` theorem with plain hypotheses and does not read
its proof; the next section reads one `BY ONLY` leaf. It is not the shared proof
front end, so `USE` and proof steps are not checked here. The fragment has no multiplication, division,
`Nat` domains, or Boolean equality.
[Typed encoding](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Thms.lean)
· [Source projection](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Source/Defs.lean)
· [Example](../../Silmaril/ProofFormats/TLA/Integer/Examples.lean)

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Audits
```

## Scoped `BY ONLY` leaves of integer theorems

The typed path above ignores the theorem's proof: every hypothesis is a premise. An
opt-in seam certifies one proof leaf instead, from exactly the facts that leaf may
use. The default `prepare` and the unscoped path are unchanged.

**Audit.** `ProofFrontEnd` already scopes citations, labels, `USE`/`HIDE` and
`ONLY`, but its `Names`, `Scope` and `resolveLeaf` are private. They are tied to a
projection that rejects `EXTENDS` and lowers with `noPrimitives`, so `<` and `+`
from `Integers` never reach them. The scoping *rules* do not depend on that
projection, so both clients take them from one module,
[`LeafScope`](#shared-leaf-scoping) (below), rather than restating them:

- TLA+2 §7.4.1: the hypotheses of a named theorem are usable only by citation, as
  `T!lab` for a whole-hypothesis label `lab :: e`. Unlabelled hypotheses cannot be
  cited.
- TLA+2 §7.2.2: `BY ONLY` uses just the cited facts and the declaration domains.
  §7.3 keeps the domain formulas of `NEW` declarations usable under `ONLY`. Pinned
  tlapm does the same: its `Forget` hides facts, not declaration domains
  ([tlapm `Proof.Gen`](https://github.com/tlaplus/tlapm/blob/f0757214c0dc34f8a5ad952481c294853738c09d/src/proof/p_gen.ml#L135-L200)).
  `ProofFrontEnd` uses the same rule for `NEW`, `TAKE` and `PICK` domains (see
  [the proof front end](tla-proof-front-end.md#suffices-assume-new-steps)).
- Without `ONLY`, tlapm also uses the theorem's hypotheses and facts made usable by
  `USE`. The seam does not read plain `BY`, so this difference never arises.

**Two contexts.** The *syntactic domain context* of a theorem is every constant it
can name: module `CONSTANT`s and its `NEW` declarations. Resolution and level
checking need all of it. The *usable fact context* of a leaf is the list of
formulas it may assume: the cited facts, plus the `NEW` domain formulas. Typing is
inferred from the usable fact context only. A constant whose only `c \in Int` is
an uncited hypothesis or assumption has no sort, and the leaf is refused.

1. **Source.** `Smt.Integer.Source.Leaf.leaf` uses the projection of
   `Source.obligation` and tags each fact with its `LeafScope.Origin`: a `NEW` domain,
   a hypothesis with its label, or a preceding module assumption with its name. It
   reads one proof: a single `BY ONLY f₁, …, fₙ` without `DEF`. Each `fᵢ` must be
   `T!lab` or a name, read and classified by `LeafScope.Name.ofCitation` and
   `LeafScope.Citation.ofName`. The front end reports every other form as `Unresolved` and
   never treats it as evidence:
   - a missing proof, `OMITTED`, `OBVIOUS`, plain `BY` or a structured proof;
   - `DEF`;
   - a citation of a theorem (this seam proves no other statement);
   - an operator definition, `INSTANCE`, `RECURSIVE` or `USE`/`HIDE` before the
     theorem. Lowering expands definitions, so one in scope would be unfolded
     whether or not the leaf names it.

   This stage is compiled code, and the example quotes its output.
2. **Selection (kernel).** `ByOnly.check` (`LeafScope.checkCitations`) requires
   each citation to name exactly one fact of the theorem, so a misspelt label,
   another theorem's label or an unknown assumption is an error. It is not a
   smaller context. `ByOnly.usable` (`LeafScope.usableFacts` with `ONLY`) filters
   the context, in source order, to the domain formulas and the cited facts. `ByOnly.obligation` is that list with the goal.
3. **Binding and checking.** `Leaf.Certificate leaf` holds an `Integer.Input` and
   a proof that its admitted obligation is `leaf.obligation`.
   `Certificate.valid_of_lrat` takes the same evidence as `Input.valid_of_lrat`
   and proves `ByOnly.Valid`: the usable facts entail the goal in every policy.
   `ByOnly.valid_statement` weakens this to the theorem's own judgment, because
   the usable facts are a sublist of its context. `Leaf.mixedReduction` is the
   composed `SoundReduction`.

The example `ScopedGap.Gap` extends `Integers`. It has `CONSTANT d` and the module
assumptions `Width == d \in Int`, `Small == d <= 1` and `Spare == d = 0`. Its
hypotheses are `NEW x \in Int`, `NEW y \in Int`, `NEW flag \in BOOLEAN`,
`Lower :: x < y \/ flag`, `Upper :: y < x + d \/ flag`, `Noise :: x * y # 7` and
`x = y`, and it proves `flag` `BY ONLY Gap!Lower, Gap!Upper, Width, Small`.

- **Usable context.** The kernel computes it as `Width`, `Small`, the three
  domains, `Lower` and `Upper`. `Spare`, `Noise` and `x = y` are dropped.
- **Certificate.** The lemma `¬(x < y) ∨ ¬(y < x + d) ∨ ¬(d ≤ 1)` has Farkas
  weights `[1, 1, 1]` and needs integrality. One RUP step refutes the
  strengthened CNF.
- **Results.** `leaf_valid` and `gap` hold in every policy. The unscoped path
  refuses the whole theorem because `Noise` uses `*`.

The controls are all kernel-checked:

- **Citations.** `Gap!Uper` (a missing label), `Other!Upper`, `Smal` and the
  theorem's own name are unresolved.
- **Typing.** Dropping `Width` leaves `d` untyped, so `Small` is refused. Citing
  `Gap!Noise` brings `*` into the usable context, which the encoder refuses.
- **Satisfiable abstraction.** The leaf's Boolean abstraction is satisfiable
  (`erased_rejects`).
- **Wrong binding.** The leaf's certificate cannot be bound to the leaf without
  `Gap!Lower` (`weaker_unbound`) or with `y < x + d + 1` (`widened_unbound`). The
  latter keeps the CNF, but its lemma has no certificate (`widened_rejects`).
  Neither the whole-theorem obligation (`unscoped_unbound`) nor `IntegralGap`'s
  input (`integralGap_unbound`) is the leaf's obligation.
- **Unresolved proofs.** The front end leaves these unresolved: `OMITTED`,
  `OBVIOUS`, a missing proof, plain `BY`, `DEF`, a `<1> QED` proof, a cited
  earlier theorem (`Bounded`; any theorem citation), and an operator definition
  or `USE` before the theorem.

Limits: the seam handles one `BY ONLY` leaf of a named `ASSUME … PROVE` theorem.
It covers no `USE`/`HIDE` and no proof steps, `SUFFICES`, `CASE`, `DEF` or
definitions in scope. The scoping rules are shared (next section), but a shared
profile would still need `ProofFrontEnd` to accept the pinned integer imports and
primitives. Certificates are supplied. The
semantics is the tagged-value `Policy` interpretation, as above.
[Leaf seam](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Leaf/Thms.lean)
· [Leaf front end](../../Silmaril/Logic/Temporal/TLA/Smt/Integer/Source/Leaf/Defs.lean)
· [Example](../../Silmaril/ProofFormats/TLA/Integer/Leaf/Examples.lean)

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Integer.Leaf.Audits
```

## Shared leaf scoping

[`LeafScope`](../../Silmaril/Logic/Temporal/TLA/LeafScope/Defs.lean) holds the
rules that decide which facts a leaf may use. It has no term language and reads
no syntax beyond fact names. `ProofFrontEnd` and the integer `BY ONLY` adapter both
use it, and a future backend can too:

| Rule | `LeafScope` | `ProofFrontEnd` | Integer leaf |
| --- | --- | --- | --- |
| Citation names (`f`, `P!…!Q`, `<n>l`; anything else refused) | `Name.ofCitation` | `Names.fact` | `Source.Leaf.citations` |
| `T!lab` names only a labelled hypothesis of the theorem being proved | `citesHypothesis` | `Names.fact` | `Citation.names` |
| A citation names exactly one fact | `lookupUnique`, `checkCitations` | hypothesis citations | `ByOnly.check` |
| Domains survive `ONLY`; facts that must be cited need a citation; `USE`d facts and `PICK` bodies are dropped by `ONLY` | `Retention`, `usable` | `Scope.usable` (`select`) | `ByOnly.usable` (`usableFacts`) |

[`Thms`](../../Silmaril/Logic/Temporal/TLA/LeafScope/Thms.lean) proves what
the rules guarantee. Selection never adds a premise (`usableFacts_sublist`,
`mem_select`). Under `ONLY`, every kept fact is cited or is a declaration domain
(`mem_usableFacts_only`, `mem_select_only`). `T!lab` names only the theorem's own
labelled hypothesis (`names_hypothesis`). A checked citation list names exactly
one fact per citation (`checkCitations_ok`).

`ProofFrontEnd` behaves as before. Its fact order (citations, then `USE`d facts,
then `PICK` bodies, then domains) and its diagnostics are unchanged, and so is its
reading of plain `BY` (citations plus `USE`d facts). Module assumptions are still
not implicitly usable, unlike tlapm. Its example suite runs unchanged.

[The two-client example](../../Silmaril/ProofFormats/TLA/LeafScope/Examples.lean)
reads one module, `SharedScope`, in both profiles. It has no `EXTENDS` and only
Boolean constants, and its leaf is `BY ONLY Keep!Held, Kind`:

- `prepare` keeps `Keep!Held` and `Kind`. The integer leaf keeps `Kind` and
  `Held`. Both drop `Spare`, `Noise` and the unlabelled hypothesis.
- Both refuse `Keep!Hld`, `Other!Held`, `Kid` and `Keep!1`.
- The integer path certifies the leaf from those facts (`leaf_valid`, `keep`).
- With `BY ONLY Keep!Held` alone, the exact checker still certifies the leaf.
  The integer path refuses it: `p` has no sort in the scoped context, and `Kind`
  is not borrowed from the module.

**Remaining configuration gap.** The integer adapter is not yet a parameterized
profile of `ProofFrontEnd`. A shared profile would need these parameters:

1. an import map and lowering signature, so that `prepare` accepts
   `EXTENDS Naturals, Integers` and lowers `<`, `+` and `Int` (today it requires no
   `EXTENDS` and lowers with `noPrimitives`);
2. theorem-level `NEW c \in S` hypotheses, tagged as declaration domains
   (`ProofFrontEnd` refuses them);
3. the leaf forms a backend accepts. The integer leaf reads only `BY ONLY` without
   `DEF`. Plain `BY`, `USE`/`HIDE` and steps need `ProofFrontEnd`'s private
   `Scope` and `resolveProof`, which are under active instance-citation work;
4. theorem citations. `ProofFrontEnd` uses earlier certified theorems as rules;
   the integer leaf refuses them;
5. the evidence checker for each leaf: the exact checker, or a bound backend
   certificate such as `Leaf.Certificate`.

Item 1 is the precondition for the rest. Until it lands, the integer front end
keeps its own projection and takes only the scoping rules from `LeafScope`. The
proposed profile adds no surface syntax.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.LeafScope.Audits
```

## Example and trust boundary

[`Examples.lean`](../../Silmaril/ProofFormats/TLA/Alethe/Examples.lean) parses
and lowers `Disjunction.FromEither`. Its two named module assumptions give
`A = 0 \/ B = 0` and `A /= 0 \/ C = 0`, and its local hypothesis gives
`B /= 0 \/ C = 0`. The solver refutes these three premises together with
`C /= 0`; Lean proves `Obligation.Valid` for the original goal `C = 0`.
The regressions reject a changed resolution pivot, a bare `unsat`, replay
with the local hypothesis removed, and an equality with a set operand.

The TLA+ parser uses partial executable definitions. The example follows the
existing data-lowering tests and quotes the output of preparation during Lean
elaboration, including the declaration identities, goal and hypotheses.
Source-to-quotation correspondence relies on the existing parser, resolver,
level checker, lowering and the fixture quotation code. The Alethe reader
also runs during elaboration and supplies a list of candidate proof steps.
The kernel checks the resulting obligation, its well-formed terms, the
semantic transport and every step of the refutation against assertions it
computes from the obligation. The Lean kernel and its standard axioms `propext`,
`Classical.choice` and `Quot.sound` are the logical trust base. The solver
binary, its verdict, the SMT-LIB renderer and the Alethe adapter supply
untrusted data. The audit checks the transitive axioms of the source reduction,
the backend replay theorem and the reconstructed property.

## Reproduction

The Lean pin is `leanprover/lean4:nightly-2026-11-05`, commit
`67dafde474fbaf278d6d7f822068549bf6e532fa`, and library dependencies use the
root [Lake manifest](../../lake-manifest.json). cvc5 is the official
[1.4.2 Linux x86-64 static release](https://github.com/cvc5/cvc5/releases/tag/cvc5-1.4.2),
build `282d5e0`. The archive and executable SHA-256 are pinned in the
[existing cvc5 receipt](../../tests/alethe/cvc5-1.4.2/receipt.json).
Lean replay requires no solver installation.

```sh
lake build --wfail +Silmaril.ProofFormats.TLA.Alethe.Examples \
  +Silmaril.ProofFormats.Alethe.Examples +Silmaril.ProofFormats.Alethe.RigidEquality.Examples \
  +Silmaril.Logic.Smt.SExpr.Literal.Examples +Silmaril.Logic.Reduction.Examples
CVC5=/path/to/cvc5-Linux-x86_64-static/bin/cvc5 scripts/alethe/check-fixtures.sh
```

The script regenerates the three typed traces from the pinned SMT-LIB forms.
To run cvc5 directly on the emitted bytes, set `CVC5` to the pinned executable:

```sh
export TLA_ALETHE_OUT="$(mktemp -d)"
lake env lean --stdin <<'LEAN'
import Silmaril.ProofFormats.TLA.Alethe.Examples

open Silmaril.ProofFormats.TLA.Alethe.Examples.RigidEquality

def exportRigidFixtures : IO Unit := do
  let some dir ← IO.getEnv "TLA_ALETHE_OUT" | throw (IO.userError "Set TLA_ALETHE_OUT")
  let out := System.FilePath.mk dir
  IO.FS.writeBinFile (out / "tla-symmetry.smt2") ⟨problem.smtlib.toArray⟩
  IO.FS.writeBinFile (out / "tla-context.smt2") ⟨contextProblem.smtlib.toArray⟩
  IO.FS.writeBinFile (out / "tla-transitivity.smt2") ⟨transitivityProblem.smtlib.toArray⟩

#eval exportRigidFixtures
LEAN

for fixture in tla-symmetry tla-context tla-transitivity; do
  "$CVC5" --dump-proofs --proof-format-mode=alethe --proof-granularity=dsl-rewrite \
    --proof-check=eager --proof-alethe-res-pivots --no-proof-allow-trust --tlimit=5000 \
    "$TLA_ALETHE_OUT/$fixture.smt2" > "$TLA_ALETHE_OUT/$fixture.alethe"
  cmp "tests/alethe/cvc5-1.4.2/$fixture.alethe" "$TLA_ALETHE_OUT/$fixture.alethe"
done
```

To regenerate the recorded Boolean-abstraction proof, set `CVC5` to the pinned executable and
export the source and solver input directly from the compiled example:

```sh
export TLA_ALETHE_OUT="$(mktemp -d)"
lake env lean --stdin <<'LEAN'
import Silmaril.ProofFormats.TLA.Alethe.Examples

open Silmaril.ProofFormats.TLA.Alethe.Examples

def exportFixture : IO Unit := do
  let some dir ← IO.getEnv "TLA_ALETHE_OUT" | throw (IO.userError "Set TLA_ALETHE_OUT")
  let out := System.FilePath.mk dir
  IO.FS.writeFile (out / "Disjunction.tla") source
  IO.FS.writeBinFile (out / "Disjunction.smt2") ⟨problem.smtlib.toArray⟩
  IO.FS.writeFile (out / "Disjunction.expected.alethe") certificate

#eval exportFixture
LEAN

"$CVC5" --dump-proofs --proof-format-mode=alethe --proof-granularity=dsl-rewrite \
  --proof-check=eager --proof-alethe-res-pivots --no-proof-allow-trust --tlimit=5000 \
  "$TLA_ALETHE_OUT/Disjunction.smt2" > "$TLA_ALETHE_OUT/Disjunction.alethe"
cmp "$TLA_ALETHE_OUT/Disjunction.expected.alethe" "$TLA_ALETHE_OUT/Disjunction.alethe"
(cd "$TLA_ALETHE_OUT" && sha256sum -c <<'SUMS'
2f1a6e9836f23e10e488c45f9c797f682495a67817ce7a39ada318be3253b5aa  Disjunction.tla
bc87a074136233b74ec91845058ba2f2678ab8bf6210c224faca356d48a8ad22  Disjunction.smt2
3cd5f3665c302675ea674c4c7bff270e1ddacf8d7887d1946698246c3f95f648  Disjunction.alethe
SUMS
)
```
