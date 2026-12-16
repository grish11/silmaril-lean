# Neel Krishnaswami’s SSA — syntactic block normalization

**Neel Krishnaswami** posed C2 in *ssa-v2*,
`notes/lab-assertions.md` §6.4. See the
[notice](../../../../NOTICES/KrishnaswamiSSA/README.md) for revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
These are new Silmaril proofs over his unchanged sequential rules.

**Every typed real, loop-free heap program has a derivably equal routed
block at the same contract.** The block can be chosen before seeing
the assertions, the input heap or either typing. This closes the
syntactic normalization question left by
[semantic flattening](../../FootprintCompleteness/Flatten/Thms.lean)
and the [typed exit retraction](../Thms.lean).

## API and source correspondence

Import [`Direct.Thms`](Thms.lean). All results use the standard heap
model with infinitely many names and decidable name equality.

| Source in the pin | New declarations | Use |
| --- | --- | --- |
| `lean/SSA/Lab/{Syntax,Eqv}.lean` | `flatten`, `rename`, `grow` | Normalize to a single-exit block up to the original `LEqv`. No typing required. |
| `lean/SSA/Trans/Dispatch.lean`, `Ref/Sound.lean` | `rewrite`, `route` | Obtain an original `Der` equation from one typing, retaining arbitrary exit assertions. |
| `notes/lab-assertions.md` §6.4 | `typedC2_iff_blocks` | Equivalence with [`BlockC2`](Defs.lean), using bare comparisons at the universal postcondition. |

The [induction](../../../Proofs/SSA/TypedCompleteness/Direct/Flatten.lean)
substitutes a normalized label for the stoup. Label products normalize
to pairs, arrows to lambdas with block bodies. Application becomes a
pure let by two beta laws. In a stoup let, normalize its label first and
pass that normal label to the induction for its body. The proof needs
no termination argument for repeatedly rewriting arbitrary terms.

The [refined argument](../../../Proofs/SSA/TypedCompleteness/Direct/Reduction.lean)
uses [S8](../../RestrictiveExits/Sequential/Thms.lean) on that equation
and the [exit transport theorem](../Permissive/Thms.lean). For
multiple exits, normalize `encode r` and use `route` to reattach
the decoder. Soundness gives agreement of the original and routed
programs on every admitted framed input. The output of `rewrite` is
a partial typing even if its input is a total typing.

This reduction retains arbitrary mixtures of reads, writes, frees
and allocations in the direct blocks. It imposes no bound on heaps
or surviving names. It does not itself compare distinct direct
blocks. The [untyped obstruction](../../AllocationFreshness/README.md)
still applies when one of the contract typings is absent.

## Reproduce

```sh
lake build --wfail +Silmaril.SSA.TypedCompleteness.Direct.Thms
make check CHECK_TARGETS='+Silmaril.SSA.TypedCompleteness.Direct.Thms'
```

Save as `DirectClient.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true DirectClient.lean`.

```lean
module
import Silmaril.SSA.TypedCompleteness.Direct.Thms

open SSA SSA.Ref SSA.Std SSA.HeapTypicality SSA.TypedCompleteness
open Silmaril.SSA.AssertionCompleteness (heapStraight realize)

-- A single routed representative works for every derivable contract.
example {Γ : Ctx sig} {l : sig.LTy} (r : Reg sig Γ l) (hr : heapStraight r) :
    ∃ u d n, Block l.erase d n (realize (model ℕ) u) ∧
      ∀ (L : LTyR (model ℕ) Γ l) (P : Assn (model ℕ) Γ) (ε : Fx),
        Der (specs ℕ) (effects ℕ) (.reg .part L (realize (model ℕ) r) P ε) →
        Der (specs ℕ) (effects ℕ)
          (.eqReg L (realize (model ℕ) r) (realize (model ℕ) (decode l u)) P) := by
  obtain ⟨u, d, n, b, e⟩ := Direct.flatten (N := ℕ) (encode_straight hr)
  exact ⟨u, d, n, b, fun _ _ _ h => Direct.route e h⟩

#print axioms SSA.TypedCompleteness.Direct.route
#print axioms SSA.TypedCompleteness.Direct.typedC2_iff_blocks
```
