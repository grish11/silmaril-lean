# Neel Krishnaswami’s fix-ignores rule

**Neel Krishnaswami** formulated the rule in *λ_lab with assertions:
the calculus* §4.9 and proved the deterministic case in *the theory*
and *the proofs*, §5.5 (M9). This topic formalizes his argument on
the original nominal tree machine. It also gives a **new semantic proof
without determinism** for the particular change of state in this rule.
The base calculus leaves that case open.

## Statement

Let `M` be the loop label with argument `x : A` and assertion
`P(x) ∗ Q(x)`. Both assertions can also depend on the immutable
environment. Assume `Q` is precise. In any whole state there is at
most one part satisfying it. Different whole states may contain
different such parts.

Write `hv Q u` for the label that exhales `Q`, inhales `Q` and
enters `u` with the original argument. For a body `t` with stoup
`K & M`, let `t_Q` be the substitution of
`⟨fst k', hv Q (snd k')⟩` for that stoup. The final exit is unchanged.
A recursive jump refills the assertion at the **next** argument.

The premise is agreement of `t_Q` with `hv Q t_Q` on `M`.
If `t` and the exit handler `s` are separately well typed,
`fix s t` agrees with `hv Q (fix s t)` on `M`. Both endpoint
typings are proved. The conclusion does not assert that inserting
havoc into an arbitrary loop preserves its behaviour.

## Public API

Import [`Silmaril.SSA.FixIgnores.Thms`](FixIgnores/Thms.lean).
The [definitions](FixIgnores/Defs.lean) use the existing
`SSA.Ref.RTm.havoc`, label syntax and stoup substitution.

| Declaration | Result |
| --- | --- |
| `precise_iff`, `den_hv`, `den_onBack` | Unique substate, entry semantics and recursive-edge semantics |
| `valid_hv`, `entry_total`, `hv_idem` | M9(a), totality of the entry map and semantic idempotence |
| `havoc_effect_not_nb`, `entry_nonblocking`, `entry_nb`, `entry_valid_nb` | Coarse effect, absence of blocked runs, and stronger semantic typing including the bound on visible names |
| `simulate_det`, `fix_ignores_det` | Theory §3.11(ii) and M9(b), using the one-round deterministic effect of `t` at exits with effect `1` |
| `entry_remainder`, `out_reset` | Each concrete successor preserves the argument and has the same remainder and subsequent reset behaviour |
| `simulate_each` | A sufficient condition for general loop simulation at one frame |
| `simulate`, `fix_ignores` | The simulation and full semantic equation for possibly nondeterministic bodies |

## Proof

The [typing proof](../Proofs/SSA/FixIgnores/Havoc.lean) uses the
removed part itself as the witness for room to refill. The existing
freshening argument makes a compatible choice available.
`valid_hv` preserves partial or total mode and forgets effects.
The composition of the ordinary exhale and inhale effects lacks
`nb`. Nevertheless, [the isolated entry map](../Proofs/SSA/FixIgnores/Nonblocking.lean)
satisfies `Machine.Nb`. The local output uses only names of the
environment, argument and local input, or names made private by the run.

Let `c` denote `t`, `H` the havoc entry and `d` the modified body
`c` followed by `H` on back edges. The premise gives the simulation
square `d ≈ H ; d`. In [the deterministic proof](../Proofs/SSA/FixIgnores/Deterministic.lean),
a round of `c` has an exit or diverges. On a back edge the total
`H` has an exit. This gives exactly the progress needed by
[`SimHyp.stepT_det`](Krishnaswami/Run/Sim/Thms.lean).
It does not require every branch of the body to be free of blocking.

The [new proof](../Proofs/SSA/FixIgnores/General.lean) uses a property
of precise havoc stronger than idempotence. From any successor of `H`,
the next exhale recovers the [same remainder](../Proofs/SSA/FixIgnores/Reset.lean).
Thus `H ; d` has identical outcomes before and after that particular
step. The premise at both states gives the same property for `d`.
This lets a divergent source run continue from **each** chosen
successor. The proof transports private names by a permutation fixing
the finite support of the simulation. It closes the divergence relation
of §3.11 without a one-outcome or progress premise on the body.

Both proofs yield `c† ≈ H ; d†`. [Composition and idempotence](../Proofs/SSA/FixIgnores/Simulation.lean)
then give the equation with `s`. The nondeterministic result does not
remove the side conditions of general simulation for arbitrary maps.

## Assumptions and limits

The atoms form an infinite type with decidable equality. The nominal
separation algebra satisfies W1 (support of a join) and W2 (compatibility
after freshening). The base machine is equivariant and invents no free
names. The theorem requires precision, the two partial typings and the
one-round agreement on every frame. No restriction to finite executions
or deterministic refills is made.

[`Ref.EqLab`](Krishnaswami/Ref/Judge/Defs.lean) is semantic validity.
[`Machine.out`](Krishnaswami/Run/Defs/Defs.lean) observes fault,
exits with final states modulo name restriction, and possible divergence.
Blocked branches contribute no outcome. The theorem concerns this
sequential observation in every frame. Syntactic derivability in
`Ref.Der` remains open. No rule, effect constructor or axiom is added
to the base calculus. The result does not assert concurrent contextual
equivalence or equality of traces.

## Source and checks

The [attributed port](../../NOTICES/KrishnaswamiSSA/README.md) of
*ssa-v2* is pinned at `80df7eaef18731316a51ccf036a32b6eb662b033`.

| Text at the pin | SHA-256 |
| --- | --- |
| `notes/lab-assertions.md`, §4.9 | `98214c6ab797b8b7feebeea7e867b7f907c57e81fff36853d9875b36abe5d55c` |
| `notes/lab-assertions-theory.md`, §5.5, lines 766–775 | `b3dc47a908c0b3fd5c13ace0a4ddc3d1aa9763a73d2a563c952b0c6d7d5a6885` |
| `notes/lab-assertions-proof.md`, §5.5 | `c6cd21c4973f3986409f6751dc051bf395a6e43523f15f96616141c580501133` |

```sh
root=Silmaril.SSA.FixIgnores.Thms
lake build --wfail "+$root"
make check CHECK_TARGETS="+$root"
lake env leanchecker --fresh "$root"
```
