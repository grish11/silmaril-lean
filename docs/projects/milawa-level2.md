# Milawa Level 2

Import `Silmaril.Logic.Milawa.Level2.Thms` for the typed checker and its
refinement of [Level 1](milawa-level1.md). An appeal uses the shared Level 1
type. `Level1.Method.ofName` keeps a Level 2 method's name in
`Method.unsupported` for Level 2 to dispatch.

## Source and clauses

The reference is ACL2 8.7 at commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
The 26 added cases below are in `LEVEL2.STEP-OKP` order. Each recognizer
requires the exact method tag, NIL extras, exactly the listed ordered child
conclusions, and a common structural substitution for all formula variables.
The three expansion recognizers additionally arity-check the supplied formula
`B`. Other methods fall back to the Level 1 dispatcher. The recursive checker
checks every child. [Dispatcher and recursion][dispatcher] · [Recognizer
generator][generator] · [Pattern compiler][patterns]

| File under `books/projects/milawa` | SHA-256 |
| --- | --- |
| [`ACL2/levels/level2.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level2.lisp) | `2a27ac4f4f8bb1c206bc2098197308ca264b4a0af95a8a0ba123d45f5a75357b` |
| [`ACL2/defderiv/context.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp) | `c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919` |
| [`ACL2/defderiv/defderiv.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp) | `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` |
| [`ACL2/build/prop.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp) | `5a703171d86298ca3d30129d4c9c13fcfcb1b30e4818738d3b7b6e147513cbd4` |
| [`ACL2/rewrite/prop.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/prop.lisp) | `59b2b213ac8b25461e111ad853786e0c9c8b6fde79779d782c3c30b9ef6db0f0` |
| [`ACL2/clauses/prop.lisp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp) | `4ca7e5decd893965ce5861be95770c5e20fef37505439ba76ecc9cb617751d37` |
| [`milawa.lsp`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa.lsp) | `7d02cc564b294aa6239567f2f368e52ce54fbbce2e81f4458c56a86da1b7c2ce` |

Here `(V X Y)` is disjunction and `(! X)` is negation. The prefix notation
preserves the source grouping.

| Method | Ordered child conclusions | Claim | Supplied formulas |
| --- | --- | --- | --- |
| [`BUILD.COMMUTE-OR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L42) | `(V A B)` | `(V B A)` | — |
| [`BUILD.RIGHT-EXPANSION`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L49) | `A` | `(V A B)` | `B` |
| [`BUILD.MODUS-PONENS`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L57) | `A`, `(V (! A) B)` | `B` | — |
| [`BUILD.MODUS-PONENS-2`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L67) | `(! A)`, `(V A B)` | `B` | — |
| [`BUILD.RIGHT-ASSOCIATIVITY`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L77) | `(V (V A B) C)` | `(V A (V B C))` | — |
| [`BUILD.DISJOINED-LEFT-EXPANSION`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L87) | `(V P A)` | `(V P (V B A))` | `B` |
| [`BUILD.DISJOINED-RIGHT-EXPANSION`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L97) | `(V P A)` | `(V P (V A B))` | `B` |
| [`BUILD.DISJOINED-CONTRACTION`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L108) | `(V P (V A A))` | `(V P A)` | — |
| [`BUILD.CANCEL-NEG-NEG`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L118) | `(! (! A))` | `A` | — |
| [`BUILD.INSERT-NEG-NEG`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L125) | `A` | `(! (! A))` | — |
| [`BUILD.LHS-INSERT-NEG-NEG`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L133) | `(V A B)` | `(V (! (! A)) B)` | — |
| [`BUILD.MERGE-NEGATIVES`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L149) | `(! A)`, `(! B)` | `(! (V A B))` | — |
| [`BUILD.MERGE-IMPLICATIONS`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L187) | `(V (! A) C)`, `(V (! B) C)` | `(V (! (V A B)) C)` | — |
| [`BUILD.DISJOINED-COMMUTE-OR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L209) | `(V P (V A B))` | `(V P (V B A))` | — |
| [`BUILD.DISJOINED-RIGHT-ASSOCIATIVITY`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L292) | `(V P (V (V A B) C))` | `(V P (V A (V B C)))` | — |
| [`BUILD.DISJOINED-ASSOCIATIVITY`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L310) | `(V P (V A (V B C)))` | `(V P (V (V A B) C))` | — |
| [`BUILD.DISJOINED-CUT`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L341) | `(V P (V A B))`, `(V P (V (! A) C))` | `(V P (V B C))` | — |
| [`BUILD.DISJOINED-MODUS-PONENS`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L351) | `(V P A)`, `(V P (V (! A) B))` | `(V P B)` | — |
| [`BUILD.DISJOINED-MODUS-PONENS-2`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L368) | `(V P (! A))`, `(V P (V A B))` | `(V P B)` | — |
| [`BUILD.LHS-COMMUTE-OR-THEN-RASSOC`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L40) | `(V (V A B) C)` | `(V B (V A C))` | — |
| [`RW.CREWRITE-TWIDDLE-BLDR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/prop.lisp#L40) | `(V (V A B) C)` | `(V B (V A C))` | — |
| [`RW.CREWRITE-TWIDDLE2-BLDR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/prop.lisp#L62) | `(V (V (V A B) C) D)` | `(V (V B C) (V A D))` | — |
| [`CLAUSE.AUX-SPLIT-TWIDDLE`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L86) | `(V (V A C) (V B C))` | `(V A (V B C))` | — |
| [`CLAUSE.AUX-SPLIT-TWIDDLE2`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L151) | `(V (V A (V B P)) Q)` | `(V (V P Q) (V A B))` | — |
| [`CLAUSE.AUX-SPLIT-DEFAULT-3-BLDR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L62) | `(V P (V A Q))` | `(V (V A P) Q)` | — |
| [`CLAUSE.AUX-LIMSPLIT-CUTOFF-STEP-BLDR`](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L50) | `(V (V A P) Q)` | `(V P (V A Q))` | — |

## Checked contract

`Level2.rule_accepts_iff_source` proves the local Boolean guard equivalent to
the stated source contract for every catalog entry and arbitrary typed
formulas and arity tables. `Level2.step_accepts_iff_source` accounts for the
claim syntax check at the dispatcher. The formalized source contract starts
from typed, well-shaped appeals. Source extraction and comparison supply the
connection to the pinned Lisp definitions.

`Level2.rules_certified` checks each symbolic recipe in the kernel. The
recipes use Level 1 propositional schema, expansion, contraction,
associativity and cut. Any formula used in a primitive step comes from
checked child conclusions or the recognizer's supplied-formula arity checks.
`Level2.refinement` proves that the executable reduction produces a checked
Level 1 appeal for every accepted Level 2 appeal, with the same claim and
context. `Level2.level_contract` gives contextual Level 1 derivability.
Raw decoding and equivalence to the historically admitted Lisp evaluator
remain outside this contract.

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level2.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level2/Tests.lean
```

[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level2.lisp#L43-L151
[generator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L324-L337
[patterns]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L683-L787
