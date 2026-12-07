# Alpha-renaming a LET binder under prime

Import `Silmaril.Logic.Temporal.TLA.AlphaRenaming.Thms`. This is the first
slice of row 14 of the [semantic coverage ledger](tla-semantic-coverage.md#dependency-ordered-backlog):
renaming a lexical `LET` binder preserves resolution and lowered satisfaction.
[Definitions](../../Silmaril/Logic/Temporal/TLA/AlphaRenaming/Defs.lean) ·
[Theorems](../../Silmaril/Logic/Temporal/TLA/AlphaRenaming/Thms.lean) ·
[Proofs](../../Silmaril/Proofs/Logic/Temporal/TLA/AlphaRenaming.lean) ·
[Fixture and controls](../../Silmaril/Logic/Temporal/TLA/AlphaRenaming/Examples.lean) ·
[SANY oracle](../../scripts/tla-alpha-renaming/check.py)

```tla
---- MODULE LetPrime ----
VARIABLES x, u
Next == (LET y == x IN y = u)' /\ x # u
====
```

The LET is under the prime, so its definition is read at the target state,
while `x # u` reads the source state: `Next` means `x' = u' ∧ x ≠ u`. The fresh
rename `y ↦ w` gives `(LET w == x IN w = u)' /\ x # u`.

## Reference semantics

- *Specifying Systems* §§17.3 and 17.5.2, the sections the ledger cites for
  lexical names: a definition or declaration may not reuse a name that already
  has a meaning in its context. A capturing or shadowing rename is therefore an
  error, not a change of meaning.
- §§17.4 and 17.5.3 (definitions and LET) and §16.2.3 (prime): a `LET`
  definition is expanded at its use, and `e'` evaluates `e` with every variable
  read in the next state. Under the prime, the expanded `y` reads `x'`.
  [Pinned book](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=335)
- Pinned SANY at `bc1b506bdcad80bb518bf3776a9161c34ff0fc4c` accepts the
  original and the fresh rename and gives `Next` level 2. It reports
  `Multiply-defined symbol` for the renames to `u` and `x`, and
  `Unknown operator` for a rename of the binder alone.

## Scope of the theorems

The compiled resolver and lowering are `partial` and private, so the kernel
cannot unfold them. `Defs` gives a total, kernel-visible account of what they do
on one fragment, which the theorems are about:

- `Expr`/`Spec`: `VARIABLES v₁, …, vₙ` and one nullary definition whose body
  uses names, prime, `=`, `#`, `/\` and single nullary `LET` declarations.
  `Spec.toSurface` builds the `Surface.Module` the parser produces for it.
- `Spec.resolve` produces the root module's binding records and reference
  table as `CheckedModule` stores them, with the resolver's sites, identities
  and `conflictingName`/`unknownName` diagnostics.
- `Spec.lower` produces the `DataElab.Term` that `Endpoints.lowerAction`
  produces: a flexible read per variable, a LET use expanded to its definition
  lowered at its home site, and the prime node's site.
- `Spec.rename new site` renames the LET binder declared at `site`, and its
  uses in the LET body. `Spec.Fresh spec new` requires `new` to be neither a
  variable, the definition, a reserved built-in nor declared by any LET.

| Theorem | Statement |
| --- | --- |
| `Expr.resolve_rename` | In any scope where `new` is unbound and below any path, renaming keeps every use and its declaration identity and respells only the binding at that site. |
| `Expr.resolve_capture` | If `new` is bound at the declaration, the renamed LET fails there with `conflictingName`. |
| `Spec.resolve_rename` | For a resolved module and a fresh `new`, the renamed module resolves to the same reference table and the same binding records with one respelled. |
| `Spec.lower_rename` | Under the same premises, the renamed module lowers to the same term. |
| `Spec.eval_rename` | The two lowered terms take the same value under every data and Boolean interpretation, rigid and source assignment, target assignment and witness assignment. |

The proofs carry a scope relation (`ScopeRel`) and an environment relation
(`EnvRel`) through the traversal. Identities are declaration sites, so they do
not depend on spellings. A name in scope cannot be redeclared below it
(`declares_of_resolve`), which keeps a renamed use from being captured.

## Fixture evidence

**Compiled** at elaboration time: parsing, `resolveWith .levelSyntax` and
`Endpoints.lowerAction` on eight source texts. `by_elab` quotes the parse
(only fragment forms are quoted), the root's bindings and references or the
diagnostic, and the lowered action.

**Kernel**:

- `parsed_*`: each quoted parse is `Spec.toSurface` of a fragment term, by
  `rfl`. `original.rename "w" letSite = some fresh`.
- `resolved_*` and `action_*`: each quoted resolution and lowering is
  `Spec.resolve` or `Spec.lower` of that term, by `rfl`.
- `fresh_resolution`: the renamed module's compiled table is the original's
  with the LET binding respelled `w`. `fresh_references`: the reference tables
  are equal. Both use `Spec.resolve_rename`.
- `fresh_eval`: the two compiled `CheckedAction`s have the same value at every
  `EndpointValuation`, by `Spec.lower_rename`.
- `original_holds`: over arbitrary endpoints, the action holds iff
  `target x = target u` and `source x ≠ source u`.

**Controls**:

- The capturing rename `(LET u == x IN u = u)'` and the shadowing rename
  `(LET x == x IN x = u)'` fail with `conflictingName` at the LET declaration,
  in the compiled resolver and in `Spec.resolve`. Neither name is fresh.
- The binder-only rename `(LET w == x IN y = u)'` fails with `unknownName y`.
- The capture reading `(LET y == x IN y = y)'` holds when the target values of
  `x` and `u` differ and the source values differ, where the original fails.
- The current-state reading `(LET y == x IN y' = u)` fails when `x` and `u`
  move to a common new value, where the original holds.
- The unprimed `(LET y == x IN y = u)` is rejected by the action selector as
  state level.
- Changing any quoted target (another fragment term, another diagnostic
  identity, another lowered module) fails the `rfl` checks. The axiom audit
  allows only `propext`, `Classical.choice` and `Quot.sound` and checks that
  `fresh_resolution` and `fresh_eval` use the general theorems.

## Limits

- The kernel does not see the source text, the parser, the resolver or the
  lowering. It checks their quoted outputs on these fixtures. Agreement of the
  compiled passes with `Spec.resolve` and `Spec.lower` on other modules is not
  proved.
- The fragment has no operator parameters, LET groups, bound variables,
  `CONSTANT`s, INSTANCE, other operators or levels other than the ones above.
  `Spec.Fresh` is global, so it is stronger than the resolver needs: it also
  excludes renaming a LET binder to the enclosing definition's name, which the
  resolver keeps out of the body's scope.
- The lexical hidden coordinate through INSTANCE, the second case named by row
  14, and the pass-to-reference denotation theorem are open.

## Checks

```sh
lake build --wfail Silmaril.Logic.Temporal.TLA.AlphaRenaming.Examples
python3 -I scripts/tla-alpha-renaming/check.py
python3 -I scripts/tla-alpha-renaming/check.py --sany
```

`--sany` builds pinned SANY with a JDK and Ant, as in the
[parser oracle](tla-parser.md#validation-and-provenance), and compares the
eight verdicts and `Next`'s level in the accepted modules.
