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
