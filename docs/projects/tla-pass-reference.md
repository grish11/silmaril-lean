# Pass to reference: certified action lowering

Import `Silmaril.Logic.Temporal.TLA.PassReference.Thms`. This is the third
slice of row 14 of the [semantic coverage ledger](tla-semantic-coverage.md#dependency-ordered-backlog),
after [alpha-renaming](tla-alpha-renaming.md). It narrows the gap between the compiled
action lowering and the proven models. A total, kernel-visible certificate
check binds the compiled lowering's output to the resolved input it came from.
A general theorem says that every certified output denotes the reference
meaning of that input.
[Definitions](../../Silmaril/Logic/Temporal/TLA/PassReference/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/PassReference/Thms.lean) ·
[Proofs](../../Silmaril/Proofs/Logic/Temporal/TLA/PassReference.lean) ·
[Clients and controls](../../Silmaril/Logic/Temporal/TLA/PassReference/Examples.lean) ·
[SANY oracle](../../scripts/tla-pass-reference/check.py)

## What is checked

`DataElab.Endpoints.lowerAction` is private compiled code. Before this slice,
the kernel only compared its outputs with a model on fixtures. Now:

- **The resolved input.** `Input.ofRegistry registry id` reads, from the
  resolver's `CheckedRegistry`, the definition that the lowering selects. It
  takes a declared nullary operator whose parsed body is a definition unit, as
  `DataElab.definitionBody` does. The result is an `Input`: the home site, the
  parsed body, and the module's reference table and binding records.
- **The admitted fragment, construct by construct.** `Shape.ofSurface` reads
  the parsed body's shape: a name with no arguments, a postfix, a prefix, an
  infix, or a LET with one nullary definition. Anything else is `none`. The
  meaning of each node comes from the resolver's reference at its site, not
  from its spelling:
  - Names: `TRUE`, `FALSE`, a variable, a constant, or a LET binder in the
    environment.
  - Operators: prime, `\lnot`, `=`, `/=`, `\land`, `\lor`, `=>` and `\equiv`.
  - `Input.lower` restates the lowering on this fragment: sites `.operand i`,
    `.letDecl 0, .body` and `.body`; a flexible read per variable; a rigid read
    per constant the signature does not admit; a LET use expanded to its
    definition lowered at its home; the prime node's site.
- **The reference meaning.** `Input.denote B rigid env site shape` gives a
  value for each pair of current and next flexible assignments:
  - variables read the current assignment, constants read `rigid`, and prime
    reads its operand at the next assignment;
  - the operators reuse the data semantics' own Boolean primitives:
    `Booleans.ofProp`, `Logic.eval` and the negation policy;
  - LET binders take their meaning from an explicit environment.
- **The certificate.**
  - `Input.certifies input term` holds when `Input.lower` of the input is
    exactly `term`. The comparison is `Term.sameCore`, a structural equality on
    the fragment's terms.
  - `CertifiedAction registry signature id` packages a compiled action with the
    selected input, the proof that the registry selects that input, and the
    proof that the check passed.
  - `lowerActionCertified` runs the compiled `Endpoints.lowerAction`, then
    `certify`. It returns the compiled result unchanged, with a certificate or
    `none`.

## Theorems

These hold for every input, environment pair and shape, not only for fixtures.

| Theorem | Statement |
| --- | --- |
| `Input.lower_denote` | If `Input.lower env site shape = some term` and the two LET environments agree (`Agrees`), the reference meaning exists and `term` evaluates to it. This holds at every rigid assignment, current and next flexible assignment and witness assignment, under every data, Boolean and external interpretation. |
| `Input.certifies_denote` | A term the check accepts evaluates to the input's reference meaning. |
| `CertifiedAction.eval_denote` | A certified compiled action evaluates, at every endpoint valuation, to `denoteDefinition` of the registry and definition. |
| `lowerActionCertified_fst` | The certified entry point's compiled result is exactly `Endpoints.lowerAction`'s, including its diagnostics. |
| `Term.sameCore_eq` | The structural comparison is sound. |

The proof is by induction on the shape: one case per construct, plus one for
the environment seam. It uses only `propext`, `Classical.choice` and
`Quot.sound`.

## Clients

```tla
---- MODULE LetPrime ----
VARIABLES x, u
Next == (LET y == x IN y = u)' /\ x # u
====
```

`LetPrime` is the unchanged fixture of [alpha-renaming](tla-alpha-renaming.md).

```tla
---- MODULE PassReference ----
CONSTANT c
VARIABLES x, u
Next == LET y == x IN (y' = u /\ ~(x = c)) \/ (u' # u => FALSE)
====
```

`PassReference` adds a constant, `~`, `\/`, `=>`, `FALSE`, and primes inside a
LET body. At elaboration time, the parser, `resolveWith .levelSyntax` and
`lowerActionCertified` run on the source text. The compiled path issues a
certificate for both clients and for the moved-prime reading
`(LET y == x IN y' = u) /\ x # u`. `by_elab` quotes each certificate's input
and the compiled action. The kernel then:

- decides `input.certifies action.term`;
- derives the meaning through `Input.certifies_denote` from the reference
  denotation, not from the compiled term. `LetPrime` holds iff
  `x' = u' ∧ x ≠ u`. The moved-prime reading holds iff `x' = u ∧ x ≠ u`.
  `PassReference` holds iff `(x' = u ∧ x ≠ c) ∨ u' = u`. These hold in every
  interpretation.

## Controls

- **Binding identity.** The check rejects the compiled action against an input
  whose reference table points one use elsewhere: the LET use or `x` at `u`,
  or the client's `c` at the variable `u`.
- **Priming.** A term with the prime removed is rejected, and so is a term
  whose prime carries another site. The original and moved-prime certificates
  do not cross. A concrete endpoint condition separates the two meanings.
- **Input.** The same reference table with the moved-prime body is rejected,
  and so is the same input with another home site.
- **Output.** A flipped `#` and a swapped variable are rejected.
- **Defaults outside the fragment.** These compiled checks show that the
  default behavior is unchanged:
  - `x \in {u} /\ x' = u`, and `Next == Inc /\ x # u` with `Inc == x' = u`,
    lower exactly as `lowerAction` lowers them and get no certificate;
  - the unprimed LET keeps its `wrongLevel` diagnostic.
- **Mutations.** Each of these made the build fail: changing a stated meaning,
  flipping a control's expected verdict, mapping `=` to `/=` in the operator
  table, reading variables at the next assignment, or replacing the `\in`
  control's body with one the certificate admits.
- **Audit.** The axiom audit is transitive. It also checks that each client's
  meaning uses `Input.certifies_denote`.
- **SANY.** Pinned SANY (`bc1b506b…`) accepts all six source texts. It gives
  `Next` level 2 for the five action bodies and level 1 for the unprimed LET:
  `python3 -I scripts/tla-pass-reference/check.py --sany`, in a JDK 17 + Ant
  environment.

## Outside the theorem

- **Parser.** The theorem is about the parsed tree. The source text is not
  part of it.
- **Resolver.** The reference table and binding records are inputs. The
  theorem uses them as the meaning of names, and it does not show that they
  follow TLA+ scoping. [Alpha-renaming](tla-alpha-renaming.md) covers that on
  its fragment.
- **Level check.** The compiled `lowerAction` still selects action-level
  definitions. The certificate does not restate the selection.
- **Compiled lowering.** The lowering itself is not proved. Each output is
  validated against its input. A certificate built by compiled code relies on
  compiled evaluation of `certify`; the kernel re-decides the check only on
  the quoted clients.
- **Not admitted.** Imported variables (only the definition's own module's
  bindings are read), calls of other definitions, operator parameters, LET with
  several or parameterized definitions, junction lists, `IF`, `CASE`, sets,
  quantifiers, `UNCHANGED`, temporal operators, INSTANCE, and primitives
  admitted by the signature all get no certificate. Their compiled lowering is
  unchanged.
- No claim is made about the TLA+ language in general.

Still open in row 14: operator parameters, and LET around hidden binders.
