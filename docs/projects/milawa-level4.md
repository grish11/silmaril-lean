# Milawa Level 4 local rules and wrapper

The pin is ACL2 **8.7** at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
The dispatcher has 34 live local method arms and delegates other tags to
`level3.step-okp`. Each node's children are recursively checked at Level 4.
The two commented auxiliary negative cases contribute no live arms.
The local modules start from the typed appeal view. [Dispatcher][dispatcher] · [Recursion][recursion]

| Pinned source file | SHA-256 |
| --- | --- |
| [`levels/level4.lisp`][dispatcher] | `09ccceeeb997eab7bbcacce0607d0e93664ca838a8a82cac9ad5a0f79f1d124b` |
| [`defderiv/context.lisp`][obligations] | `c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919` |
| [`clauses/aux-split-support.lisp`][positive] | `8ed56d0c0b7c4560910d3000af39b1d92e6d582ae44593f476d3ce48a68980a7` |
| [`clauses/update-clause-bldr.lisp`][updates] | `7bb1cb15d636d90cb3236ab5cdc16d27eaaebfb100101dc7635cf6aa5fee4bbe` |
| [`build/pequal.lisp`][substitution] | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |

## Wrapper context gate

Import `Silmaril.Logic.Milawa.Level4.Wrapper.Thms` for the context part of
`level4.proofp`. `Wrapper.check_iff` characterizes this gate independently
of tree checking. It compares the first arity bindings for `NOT`, `EQUAL`,
`IFF` and `IF` with 1, 2, 2 and 3 respectively. It requires six distinct
formulas in the axiom table and twenty-nine in the theorem table. Formula
membership is syntactic. The source tests the gate once in the wrapper,
including when every method in the proof belongs to an earlier level.
[Level 4 wrapper][wrapper] · [Level 3 wrapper][level3-wrapper]

The builder tables record direct axiom and theorem uses from `defderiv`
proofs and inherit memberships from their builder calls. Explicit
`defobligations` registrations add their listed formulas and the formulas
in the named builders' tables. Reading the pinned source registrations
gives five axiom and nineteen theorem memberships inherited from Level 3.
The new axiom is `definition-of-not`. The ten new theorems are listed below.
`Wrapper.addedAxioms` and `Wrapper.addedTheorems` give their formulas.
[Obligation expansion][obligations] · [Level 4 registration][registration]

- `clause.cases-lemma`.
- `clause.theorem-aux-split-positive` and `clause.theorem-aux-split-negative`.
- `clause.theorem-standardize-equal-nil-x`, `clause.theorem-standardize-equal-x-nil`,
  `clause.theorem-standardize-iff-nil-x` and `clause.theorem-standardize-iff-x-nil`.
- `rw.crewrite-rule-lemma`.
- `theorem-if-redux-nil` and `theorem-if-when-same`.

`Wrapper.Facts.caseSplit` projects the exact `clause.cases-lemma`
membership and the first-binding `IF` arity from this gate.
`CaseSplit.derives_from_wrapper` uses that projection for both case-splitting
rules. [Case-splitting rules](milawa-level4-case-split.md)

## Auxiliary split rules

Import `Silmaril.Logic.Milawa.Level4.AuxSplit.Thms` for four local rules.
Let `L(t)` be `¬(t = 'NIL)` with object-language `PEQUAL*`. For terms
`x`, `y`, `z`, the two positive branch formulas are
`A = L(NOT(x)) ∨ L(y)` and `B = L(x) ∨ L(z)`. Write
`R = L(IF(x,y,z))`. The negative branch formulas are
`A′ = L(NOT(x)) ∨ L(NOT(y))` and `B′ = L(x) ∨ L(NOT(z))`, with
`R′ = L(NOT(IF(x,y,z)))`. [Positive builders][positive] · [Negative builders][negative]

| Method | Claim | Child conclusions in order |
| --- | --- | --- |
| `CLAUSE.AUX-SPLIT-POSITIVE-BLDR` | `R` | `A`, `B` |
| `CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR` | `R ∨ P` | `A ∨ P`, `B ∨ P` |
| `CLAUSE.AUX-SPLIT-NEGATIVE-BLDR` | `R′` | `A′`, `B′` |
| `CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR` | `P ∨ R′` | `P ∨ A′`, `P ∨ B′` |

The local guards require NIL extras, exact syntactic matching, and just the
two ordered children. The generated recognizers consult the arity table
only for separately supplied term or formula premises, so these proof-only
local rules make no arity tests. `AuxSplit.sourceOk_iff` proves this
characterization. For every local acceptance, `AuxSplit.derives` proves
the exact claim from the wrapper gate and contextual Level 1 derivations
of the children. `AuxSplit.witness` yields a checked Level 1 appeal in that
same context. [Generated recognizer][generator]

`Silmaril.Logic.Milawa.Level4.SplitExtensions.Thms` adds three auxiliary
split rules. `CLAUSE.AUX-SPLIT-POSITIVE-1-BLDR` checks the claim
`(R ∨ P) ∨ Q` with children `(L(NOT(x)) ∨ (L(y) ∨ P)) ∨ Q` and
`(L(x) ∨ (L(z) ∨ P)) ∨ Q`, in that order. Its derivation reassociates
the children and uses the positive split with tail `P ∨ Q`.
[Positive split 1][positive-one]

`CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA1-BLDR` replaces `L(b)` with
`L(a)` in `(L(b) ∨ P) ∨ Q`. `CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA2-BLDR`
does so in `L(b) ∨ P`. Both take the original disjunction first and
`IFF(a,b) = 'T` second. The witnesses use the checked Level 3 disjoined
builders in the same context. All three guards require NIL extras and
have no local arity-table checks. [Double-negate builders][double-negate]

## Literal replacement rules

Import `Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Thms` for the four
equality-based default split and clause update rules. They use the same
two ordered patterns, with distinct method tags. [Default split][defaults] · [Clause update][updates]

| Methods | Claim | Child conclusions in order |
| --- | --- | --- |
| `CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR` and `CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR` | `L(a) ∨ P` | `P ∨ L(b)`, `a = b` |
| `CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR` and `CLAUSE.AUX-UPDATE-CLAUSE-LEMMA2-BLDR` | `(L(a) ∨ P) ∨ Q` | `P ∨ (L(b) ∨ Q)`, `a = b` |

All four local guards require NIL extras. The equality orientation and the
disjunction association are exact. The builders instantiate the inherited
`theorem-substitute-into-not-pequal` membership under the wrapper and move
the replaced literal to the required position using Level 1 propositional
rules. `sourceOk_iff`, `derives` and `witness` give the local contracts.
[Substitution theorem][substitution]

## Draft recursive checker

`Silmaril.Logic.Milawa.Level4.Draft.Thms` exposes the typed checker for
27 of the 34 Level 4 arms, including the [cutoff](milawa-level4-limsplit-cutoff.md)
and the [case-splitting rules](milawa-level4-case-split.md). The seven unported
Level 4 tags are listed as `.unported` in `Draft.dispatch` and reject at
their own dispatch arm. Other methods delegate to
`Level3.step`, and every immediate child is checked recursively by Level 4.
The wrapper checks its context once. `Level4.SourceContext.toLevel3` proves
that the same context has all the inherited Level 3 memberships and
first-binding arities needed by `Level3.step_derives`.

`Draft.step_iff_source` and `Draft.accepts_iff_source` describe acceptance
for the implemented arms and the inherited steps. `Draft.checked_witness`
gives a checked Level 1 appeal in the supplied context, independently of
the guard computation. `Draft.check_sound` applies with an explicit
compatible interpretation satisfying that context. The draft acceptance
theorems cover just the implemented arms and fallback. [Dispatcher][dispatcher]

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level4.Draft.Tests
```

[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L47-L113
[recursion]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L198-L228
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L337-L347
[level3-wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level3.lisp#L370-L381
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L840-L994
[registration]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L116-L171
[positive]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L94-L202
[positive-one]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L173-L186
[double-negate]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L63-L87
[negative]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L205-L289
[generator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L436-L451
[defaults]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L412-L439
[updates]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/update-clause-bldr.lisp#L88-L111
[substitution]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L112-L120
