# WHILE comparisons and name queries

Import [Enriched.Thms](../../../Silmaril/Logic/WhileInstitution/Enriched/Thms.lean)
and open `Silmaril.Logic.WhileInstitution.Enriched`.
For a category of signatures, supply functors `P` for programs and `N` for
names, and a fixed observation type `O`. The [definitions](../../../Silmaril/Logic/WhileInstitution/Enriched/Defs.lean)
give a plain presentation `plain P N O` and its institution `inst P N O`
with discrete model categories.

## Questions at one signature

| Sentence | Meaning in model `M` |
| --- | --- |
| `.compare (.eq p q)` | The outcome sets of `p` and `q` are equal. |
| `.compare (.le p q)` | Every outcome of `p` is an outcome of `q`. |
| `.all p k xs` | Every name in `xs` belongs to `M.names p k`. |
| `.disjoint p k xs` | No name in `xs` belongs to `M.names p k`. |

`holds_singleton` gives membership with `xs = {x}`. Sets can be infinite.
The property tags distinguish occurrence, syntactic read or write, a static
parallel warning, may or must read or write, and may-race. Abstract models
assign sets freely to these tags. Even two programs with equal outcome sets
can have different name sets.

## Changing signatures

For a signature arrow, write `f` and `g` for its program and name maps.
`Sentence.map` sends `p` to `f p` and `xs` to its direct image under `g`.
`Model.pull` uses the target outcomes of `f p` and takes the inverse image
of each target name set. `holds_map` proves satisfaction in both directions,
including when names collide. For a separately chosen source model, `pull_eq`
asks for outcome equality and membership agreement at each mapped name.
`holds_map_of_pull_eq` then transports every sentence.

Extra target names are invisible to the reduct. For example, if a target
write set contains both the renamed `x` and a fresh name, the source write
set may be exactly `{x}`. Claiming that the target writes *only* the renamed
`x` would be unsound. Neither probe makes that claim.

`comparisons` includes the [comparison institution](while-institution.md)
by wrapping sentences and forgetting the name sets of models.
`comparisons_modelExpansive` extends any outcome assignment by empty name
sets. Consequently `comparisons_faithful` reflects semantic consequence for
arbitrary comparison premises. This result quantifies over all assignments.
It gives no realization or adequacy theorem for a language implementation.

## Check

```sh
lake build --wfail +Silmaril.Logic.WhileInstitution.Enriched.Thms
lake env leanchecker --fresh Silmaril.Logic.WhileInstitution.Enriched.Thms
```
