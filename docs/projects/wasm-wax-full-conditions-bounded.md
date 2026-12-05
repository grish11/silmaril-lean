# Wax bounded condition search

`Silmaril.Wasm.Wax.Full.Conditions.Bounded` provides an exact fallback for
configuration products that exceed the exhaustive enumeration budget.

The search assigns variables from the highest mixed-radix position to the lowest
one. This makes each partial assignment a contiguous suffix of the existing
`decode` order. A three-valued evaluator tracks known and unknown guard results.
When every guard result is known, the search records the suffix's first
configuration and skips the rest. The result keeps one representative for every
distinct outcome vector, in the same earliest order as `configurations`.

The dispatcher `boundedConfigurations` retains `configurations` for products at
or below the budget. Larger products use the pruned search. The outcome cap and
search budget return the existing `Conditions.Exit` errors, so a hard case cannot
be reported as successful coverage.

Duplicate variable names use the existing enumerator. Its lookup semantics can
shadow an earlier binding, which is outside the unique-name assumption needed by
the pruning traversal.

The next integration step belongs to owner task `b06e2003`. Its Pipeline change
should replace the direct `Conditions.configurations` call with
`Conditions.boundedConfigurations`, while retaining the current diagnostic
mapping. The owner plan can continue to consume the returned representatives
because satisfiability and outcome-vector deduplication remain exact. The
representative order is preserved for isolated per-configuration lowering.
