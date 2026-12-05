# ACL2 8.7 mutual list recursion: SIL-EVENS and SIL-ODDS

`acl2-8.7.json` was written by stock ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` (tree
`66d80ea68f664b931f8982b607fe2305f3cec0e4`), built with SBCL 2.5.2.
It used the existing `export_bit_selection.export` driver.

## The samples

`tests/logic/acl2/recursion-mutual-samples.lsp` admits one synthetic
`MUTUAL-RECURSION` block. Both members are unary, guarded by
`(TRUE-LISTP X)` and declared `:verify-guards t`. Each calls the other on
`(CDR X)`:

```lisp
(sil-evens x) = (if (endp x) 'nil (cons (car x) (sil-odds (cdr x))))
(sil-odds x)  = (if (endp x) 'nil (sil-evens (cdr x)))
```

ACL2 admits both members with measure `(ACL2-COUNT X)` and verifies their
guards. Both are `:common-lisp-compliant`.

The export records, for each member:
- formals, measure, guard and translated body;
- symbol class;
- ACL2's guard conjecture after `:limited` simplification.

It also records the guards and logical bodies of ENDP, CAR, CDR,
TRUE-LISTP and LISTP.

### The edited clique

The samples also submit an edited copy of the block. In it,
`SIL-ODDS-STUCK` calls `SIL-EVENS-STUCK` on `X` itself rather than on
`(CDR X)`, so that cross call drops the decrease.

ACL2 8.7 rejects the event. Neither function is defined afterwards, and the
export records `(NIL NIL)` from `function-symbolp`. That pair is the pinned
evidence.

The export run's transcript, which is not pinned, gives the reason: "No
:MEASURE was supplied with the definition of SIL-ODDS-STUCK. Our heuristics
for guessing one have not made any suggestions."

The rejected event has no ACL2 translation. The generator quotes its bare
`NIL`; every other form in it is already translated syntax.

The fixture is pinned by SHA-256
`129ac8b42b129bdfe4f52abd724f00137a0df9144fbe89e512b63415b765e00f`.
Two exports were byte-identical.

## Existing mutual coverage

- **`Silmaril/Logic/ACL2/Recursive/Tests.lean`:** admits a synthetic
  two-member block (SILMARIL-LEFT and SILMARIL-RIGHT) with different arities
  and measure positions. It also checks computations across the mutual calls
  and rejects malformed certificates. Its recursive IR is hand-written, with
  no translated source, guards or ACL2 export.
- **`Silmaril/Logic/ACL2/NatListMeasure/Tests.lean`:** checks measure
  decreases for the measure terms of an ACL2 mutual block. It does not
  lower bodies.

This example is the first to take an ACL2-exported mutual block through the
shared lowering. It adds source equations and guard closure across member
symbols.

## What the Lean side proves (`RecursiveMutual/Upstream`)

There is no new IR, lowering, evaluator or certificate format.

### Admission

The shared list-profile lowering (`Translated.Recursive.lowerBody`) lowers
both checked bodies into one two-member `Recursive.Block`. The block's
`body` selects by member symbol. Two per-member CDR certificates are
accepted (`accepted`):
- `.ite (.apply [.base, .cdr 0]) .base` for SIL-EVENS;
- `.ite (.cdr 0) .base` for SIL-ODDS.

`OrdinalAdmission` admits the block with the ACL2-COUNT-style CDR size
(`terminates`). `evensTotal` and `oddsTotal` interpret the two members.

### Source equations

`evens_equation` and `odds_equation` give the checked translated body of
each member, evaluated under the source interpretation, equal to that
member's admitted value. Both come from the generic
`Translated.Recursive.lowerBodyWith_sound` (#8135), with:
- the list-profile `laws`;
- one `memberLaw` covering both symbols;
- `Terminates.interpret_unfold`.

### Guards

- **Verification:** `evens_verified` and `odds_verified` check each body's
  guard obligation from `(TRUE-LISTP X)`.
- **Agreement:** guarded execution of each body, run once, returns the
  admitted value on proper lists (`evens_guarded`, `odds_guarded`). This
  uses `RecursiveGuards.guarded_agrees`.

### Guard closure across members

- **`member_guard_iff`:** the source guard table's guard of the member
  symbol at an activation is `(TRUE-LISTP X)`, for both members.
- **`mutual_step`:** a guarded activation of either member sends the guard
  to all its activations, including those of the other member. It comes
  from the generic bridge `Translated.Recursive.lowerBodyWith_guards`
  (#8153) and the member's checked obligation. It is not assumed per
  definition.
- **`mutual_activations`:** from a guarded call of either member, every
  activation reached (`Recursive.Block.Reaches`, #8143) is guarded. At an
  SIL-EVENS or SIL-ODDS activation, guarded execution of that member's body
  (run once) returns the activation's admitted interpretation.
- **`mutual_activations_wf`:** no chain of activations is infinite.
- **`evens_activates_odds`:** a concrete cross-member activation. SIL-EVENS
  on `(1 2)` activates SIL-ODDS on `(2)`.

### The edited clique: two separate results

- **Lean's checker** (`stuck_rejected`):
  - both edited bodies lower through the same shared lowering;
  - SIL-EVENS-STUCK's body is accepted by SIL-EVENS's certificate;
  - for every measure argument, no certificate accepts SIL-ODDS-STUCK's
    body. Its cross call passes `X`, and a CDR certificate accepts only
    `(CDR X)` under a `(CONSP X)` fact. So no block certificate for the
    edited clique is accepted.
- **ACL2's pinned outcome:** recorded as `evensStuckAdmitted = false` and
  `oddsStuckAdmitted = false`, from the export. The Lean theorem restates
  these generated constants and does not derive them.

The two agree here, but neither is derived from the other. The certificate
checker is sufficient, not complete. Its rejection of a particular
certificate shape is not a claim about ACL2's measure heuristics.

### Model assumptions

- ENDP, CAR, CDR, CONSP, NOT, EQ, LISTP and TRUE-LISTP are supplied object
  functions.
  - The guards of ENDP, CAR and CDR are this fixture's exported guards
    (`guard_table`): each is lowered and evaluated under the same
    interpretation.
  - TRUE-LISTP, the members' guard, and LISTP satisfy this fixture's
    exported logical bodies (`callee_bodies`).
  - These exported terms are byte-identical to the SIL-COPY fixture's, so
    the proofs are SIL-COPY's, restated for this fixture.
  - ENDP is `(not (consp x))`. Its exported body `(ATOM X)` is not checked
    here, because ATOM is not in this signature; the pinned BINARY-APPEND
    export checks that chain.
- SIL-EVENS and SIL-ODDS are guarded by `(TRUE-LISTP X)` and interpreted by
  the admitted block.
- The stuck names are declared only so that the edited bodies lower. They
  have no semantics.

### Not covered

- **ACL2's clauses:** the exported guard-conjecture clauses are generated
  but not checked against the interpretation. Each member has three
  clauses, textually identical to SIL-COPY's. The third, `(NOT (TRUE-LISTP X))
  ∨ (ENDP X) ∨ (TRUE-LISTP (CDR X))`, is the cross call's guard.
  SIL-COPY replays its clauses (`copy_clauses`) with `clauseHolds`, a
  helper local to that example; there is no shared clause API. Replaying
  them here would need that helper moved into a shared header or copied.
  This change does neither; `evens_verified` and `odds_verified` check the
  checker's own obligations instead.
- **Full semantics:** a fully recursive guarded execution semantics is not
  defined.
- **Larger blocks:** blocks with members of different arities or
  non-CDR measures are not covered.

## Reproduce

Follow `corpus/acl2/bstar-samples/README.md` to build `saved_acl2` and
certify `std/util/bstar`, then run:

```sh
python3 -B tests/logic/acl2/export_recursion_mutual.py "$work/acl2" "$work/recursion-mutual.json"
cmp "$work/recursion-mutual.json" corpus/acl2/recursion-mutual-samples/acl2-8.7.json
python3 -I tests/logic/acl2/check_recursion_mutual.py
lake build --wfail +Silmaril.Logic.ACL2.Translated.RecursiveMutual.Upstream.Tests
```
