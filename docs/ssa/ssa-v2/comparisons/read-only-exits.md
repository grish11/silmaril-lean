# S8 · Partial rewrites at read-only entries

**Two read-only partial typings suffice for full λ_lab lifting on the
standard threaded heap.** The equation is derivable with either flag,
even when neither program admits a total typing. The proof allows
arbitrary feedback types, allocation, scheduler choice, and all the
original typing rules. It imposes no condition on the intermediate
rewrites.

[Neel Krishnaswami][notice] wrote *ssa-v2* and its calculi. At
`80df7eaef18731316a51ccf036a32b6eb662b033`, see
`notes/lab-assertions.md` §6.1, `notes/lab-assertions-issues.md`
issue 2 and `notes/concurrent/theorems.md` §6.1. He asks about
multi-step lifting. The results here are new Silmaril proofs in
his unmodified `lean/SSA/Conc/{Embed,Rules,EqLaw}.lean` calculus.

## Use the result

Import [`Silmaril.SSA.RestrictiveExits.ReadOnly.Thms`][header].
Use the standard `thr`, `specs`, `eff`, `ax` with any infinite
decidable name type. The comparison concerns embedded real programs.
The source premise is `LEqv`, including pure uniformity. The conclusion
is a `CDer` equation.

| In `Silmaril.SSA.RestrictiveExits.ReadOnly` | Contract |
| --- | --- |
| `heap_reg e d ro f so`, `same_reg` | Two partial typings at the same entry and exits, with possibly different read-only grades. Derive the region equation and recover the original grade on the replacement. |
| `heap_lab e d f ro` | Two partial label typings at the same refinements. Only entries with an inhabited input assertion need to promise read-only behavior. |
| `heap_at` | Read-only witnesses for both regions at the same input may use separate exit contracts. A single partial typing at the desired exits suffices. |
| `noExit`, `noExit_at`, `noExit_eq` | Keep the label shape, put a false assertion at every arrow, and equate any two labels typed at these entries. |
| `nonreturning` | Two read-only regions also typed at impossible exits are equated at any exit contract, even without a source equation. |
| `inductive_of_no_divergence`, `empty_of_no_exits`, `split` | Strengthen a partial precondition at a single input. Keep the same specification and exclusion sort. |

The [client][client] pads a two-entry loop with an unreachable block.
On the empty heap the first entry returns in one round. The second
jumps to itself. The client proves that neither layout of the second
entry has any total grade, and derives both the label and region
equations.

## Why the two cases cover the input

1. The [proof][proof] compares the partial calculation to concrete
   runs. For an unframed fault-free first segment, absence of divergence
   upgrades `wp Q` to `twp Q`. Absence of ordinary exits gives
   `wp (fun _ => ∅)`. This works for any exit family `Q`. To match
   abstract allocations, the [two-heap relation][allocation] can
   extend the correspondence between names. A finite run avoids
   the support of its continuation. A failure to reach a pre-fixed
   point of the total calculation would give a concrete infinite
   sequence of recursive visits.
2. In Krishnaswami's `Conc/EqPoolRoCut` and `Thread/PsiRo`, the
   read-only typing implies agreement of the first segment with
   bottom or with a return. This gives the required alternative
   separately for each input. The two calculated families are
   equivariant, so they can serve as assertions for `eqOr`.
3. On the inductive inputs use [total lifting][total]. On the others
   [full equality preserves the partial calculation][uniform], so both
   regions can be typed with impossible exits. Route ordinary results
   to unit. Label η and `eqBot` show that either region absorbs every
   subsequent real continuation. Exchange the two adapted regions by
   `CLaw.commuteRo` and remove the unreachable suffix on each side.
   Label η and projection reduce the label case to region comparisons.

The premise concerns **derivable read-only grades on both endpoints**.
The split needs only one such grade. Commutation uses both. The
operational lemmas alone do not discharge either syntactic premise.
[Unrestricted partial outer lifting][outer] remains open. In particular,
the scheduler's two `Fx.none` typings supply no read-only witnesses.

## Reproduce

```sh
t=Silmaril.SSA.RestrictiveExits.ReadOnly.Thms
lake build --wfail "+$t"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/ReadOnlyExits.lean
lake env leanchecker --fresh "$t"
make check CHECK_TARGETS="+$t"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[header]: ../../../../Silmaril/SSA/RestrictiveExits/ReadOnly/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/RestrictiveExits/ReadOnly
[client]: ../../../../tests/ssa/ReadOnlyExits.lean
[allocation]: ../../guides/ssa-allocating-exits.md
[total]: ../../guides/ssa-heap-total.md
[uniform]: ../../guides/ssa-uniform-exits.md
[outer]: partial-outer.md
