# Milawa Level 3

The typed interface uses the [Level 2 predecessor](milawa-level2.md), the
shared `Formula` and `Context`, and an appeal tree with method-specific
`Level3.Extras`. Pass `.inherited` for Level 1 and Level 2 extras,
`.formulas` for multi-associative expansion, and `.subset` for generic
subset. The two formula-list forms preserve order and duplicates.

## Predecessor interface

- `Silmaril.Logic.Milawa.Level3.Defs` exports `Level3.Appeal`,
  `Level3.Appeal.claim` and `Level3.Extras`. Method names use
  `Level1.Method.ofName`.
- `Silmaril.Logic.Milawa.Level3.Context.Thms` exports `checkContext`,
  `SourceContext` and `checkContext_iff`. The wrapper checks exact
  membership of the five axioms and nineteen theorems in their respective
  tables. It checks first-match arities `NOT/1`, `EQUAL/2`, `IFF/2` and
  `IF/3`. The source checks this once at the outer wrapper before visiting
  the tree. Higher-level dispatch falls back to the predecessor's local step
  rather than applying that standalone wrapper to a subtree. [Source wrapper][wrapper]
- `Level2.reduceStep_spec` produces a checked Level 1 witness from a Level 2
  step with already checked children. `Level2.step_derives` gives the
  corresponding derivability statement for those children in the same
  context.

The staging branch currently exports the typed appeal, the Level 2 step
theorems, and the exact Level 3 context gate. The Level 3 rule dispatcher and
its witness theorem are in development.

## Source pin

The source is ACL2 8.7 at commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
The dispatcher and wrapper book `ACL2/levels/level3.lisp` has SHA-256
`1674b1f8e708b763a506c29ae9d2d22c165fdfb2b6083addca0aa6e278a0d865`.
The wrapper expands `@obligations level3.step-okp` into structural
membership checks for the inherited axiom and theorem formulas.
[Dispatcher][dispatch] · [Obligation expansion][obligations]

[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level3.lisp#L371-L381
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level3.lisp#L47-L191
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L910-L933
