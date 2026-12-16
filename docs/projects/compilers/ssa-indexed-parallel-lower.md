# Indexed LetPar and LetParCase

**Neel Krishnaswami** wrote *ssa-v2* (revision
`80df7eaef18731316a51ccf036a32b6eb662b033`). Its
`notes/lab-assertions-par.md` motivates the parallel binding form with
independent branches and a shared continuation. The
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) describes the pinned
development and third-party provenance. The finite syntax, institution
comparisons and counterexamples here are new Silmaril work. They extend
the [native observation institutions](../../../Silmaril/SSA/Isotope/Institution/Parallel/Thms.lean)
and leave Krishnaswami's port unchanged.

Import `Silmaril.SSA.IndexedParallel.Lower.Thms`. Names below are relative
to `Silmaril.SSA.IndexedParallel.Lower`.

## What is equivalent

| Native institution | Indexed comparison | Required value structure |
| --- | --- | --- |
| `LetPar.observation Γ D` | `letParIso Γ D p` | Products and unit |
| `LetParCase.observation Γ D` | `letParCaseIso Γ D p` | Also coproducts and empty |

Both comparisons are natural isomorphisms of functors into rooms. The
parameters fix the native type and effect universes, value interpretation
`D`, free context `Γ` and decidable equality on free names. In each room
the native models range over lawful monads, typed instruction
interpretations and arbitrary polymorphic binary parallel operations.
There is no iteration, purity, subtyping, bottom effect or pairing law
hypothesis. The [iterative tier](ssa-indexed-parallel.md) has a different
model class and different sentences.

* **Signatures.** `InstrSig τ ε` allows maps of opcodes preserving both
  types and the effect. `Profiles.Interface` also allows grouped products
  and, in the case tier, sums over existing native types. `Profiles.split`
  expands both interfaces of each opcode and quotes native types as leaves.
  `Profiles.equivalence` uses the category whose arrows preserve the
  **expanded** interfaces. For free simple types,
  `IndexedLambdaSSA.Signatures.equivalence` gives recursive quotation down
  to atoms. Both plug into `Profiles.forward`, `backward` and `between`.
  `roundTrip` and `nativeRoundTrip` identify the entire composite corridors
  with transport along the signature unit and inverse counit.
* **Sentences.** An `Equation` chooses a bound context, result type and two
  typed terms modulo identical binary expansion, **including** typing
  evidence. `Term.expand_quote` recovers every native derivation exactly.
  `Term.class_roundTrip` gives the converse on classes.
  `Term.indexed_not_injective` shows why the raw converse fails.
  `Term.expand_map` and `Term.quote_map` prove naturality of both syntax
  operations. `sentences` is the resulting bijection. `map_equate`
  identifies the action on classes with relabelling each opcode in place.
* **Models and truth.** `reduct` identifies the full model functor.
  A strict model arrow preserves pure, bind, the supplied parallel operation
  and instruction evaluation. `expand_hom` proves that it preserves each
  expanded computation. `expand_reduct` commutes evaluation with a change
  of opcodes. `sat_expand` tests equality of the computations at every
  value environment. `compare`, `compare_trans` and `coInsIso` package the
  comparisons over common normalized signatures.

## Syntax and order

`Term t p P Γ β A` admits profiles `.binary`, `.unaryBinary`, `.indexed`
and `.mixed`. A node carries its spelling and a heterogeneous family
`X : Fin k → τ`. Use a chosen enumeration to give named fields an order.
`result` and `choice` use unit and empty at zero, the payload at one,
and an unpadded right fold thereafter.

* `tuple` sequences its fields from left to right. `par` forks at each
  binary node. `letTuple` destructures one computed product. `bindPar`
  passes all branch results to its body. Every branch sees the *original*
  environment. The last field is the newest slot. `slot` takes a field
  index in declaration order. `get` computes the tuple before projecting.
* A nullary parallel binder runs just its body. A nullary tuple eliminator
  still executes its scrutinee. A unary binder uses a single let. At two
  the native pair, fork and two-slot destructor are recovered exactly.
* `tag` and `switch` require `t.HasCase`. Zero alternatives give native
  abort and no possible tag. A singleton requires no injection. Larger
  switches skip intermediate right-sum slots in each arm so the payload and
  ambient variables remain in scope. There is no loop node.

## Checks and limits

The [regression client](../../../Silmaril/Proofs/SSA/IndexedParallel/Lower/Regression.lean)
uses a state monad logging zero at each fork and a positive number on each
read. `first_log` and `left_log` return the same first field of a
three-branch computation with traces `[0,1,0,2]` and `[0,0,1,2]`.
`regrouping_fails` refutes satisfaction of the proposed reassociation.
`permutation_fails` detects an exchange even after correcting the
projection. `selected_log` checks a switch with repeated payload types,
a captured slot and unused effectful arms. The client also exercises
nullary and unary forms, a non-injective opcode map and mixed interfaces.

The comparison preserves the specified grouping and order. It does not
quotient by all observational equalities or assert soundness of the
native parallel rewrite theory in arbitrary observation models.

```sh
lake build --wfail +Silmaril.SSA.IndexedParallel.Lower.Thms +Silmaril.Proofs.SSA.IndexedParallel.Lower.Regression
make check CHECK_TARGETS="+Silmaril.SSA.IndexedParallel.Lower.Thms +Silmaril.Proofs.SSA.IndexedParallel.Lower.Regression"
lake env leanchecker --fresh Silmaril.Proofs.SSA.IndexedParallel.Lower.Regression
```
