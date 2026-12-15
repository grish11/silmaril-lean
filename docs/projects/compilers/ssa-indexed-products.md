# Ordered finite products and coproducts

**Neel Krishnaswami** developed the calculi and binary presentations motivating
this extension. The source revision is `80df7eaef18731316a51ccf036a32b6eb662b033`.

- *λ_iter, EEC with iteration, and the label calculus*, `notes/lambda-iter-and-eec.md`,
  §§1.1–1.4, 2.1 and 3.2, and `lean/SSA/{Iter,EEC,Lab}/Syntax.lean`.
- *λ_SSA, ordinary SSA, and the label calculus*, `notes/ssa.md`, §§1–3, and
  `lean/SSA/{Lex,Ord}/Syntax.lean`. Its §1 follows Jad Ghalayini and Neel
  Krishnaswami, [The Denotational Semantics of SSA](https://arxiv.org/abs/2411.09347v2),
  especially Figures 8–10 and 14–20.

The ordered encodings, quotient construction and comparison proofs here are
new Silmaril work. They leave the source calculi and their rules unchanged.

## Shared interface

Namespace `Silmaril.SSA.IndexedProducts`. The lightweight `Defs` header
provides `fold nil bin A` for any syntax or semantic carrier. On 0, 1 and 2
fields the results are respectively `nil`, `A 0` and `bin (A 0) (A 1)`.
Larger arities associate to the right in increasing index order. `Tuple` and
`Variant` use dependent functions and tagged dependent pairs. `BProd` and
`BSum` use the fold with `PUnit`/`Prod` and `PEmpty`/`Sum`.

`Split Raw Normal` takes an expansion, a quotation, and a proof of
`expand_quote`. Identical expansion defines the quotient relation.
