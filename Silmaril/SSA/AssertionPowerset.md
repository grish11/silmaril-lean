# Neel Krishnaswami’s assertion powerset model

**Neel Krishnaswami** wrote *λ_lab with assertions: the calculus, powerset
version*, `notes/lab-assertions-powerset.md` in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. The note’s SHA-256 is
`603629190d8b3ee940f5b1d15d467fbe4cd77757232f379365317e93ea108922`.
The model and proof proposals are his. This topic contributes new Lean proofs.
It leaves the [attributed port](../../NOTICES/KrishnaswamiSSA) unchanged.
The categorical and language interfaces are Krishnaswami’s. The powerset
operations are [Silmaril’s catastrophic semantics](../Semantics/Relational/UB/WP/Thms.lean),
built on Mathlib.

## Finite outcomes and faults

A behaviour takes an initial state to a set of pairs of exits and final states,
or a distinguished fault above all such sets. The empty set gives no returns.
There is no separate observation for infinite paths. A single reachable fault
discards all possible returns. All results below use partial correctness.

| Source | API in `Silmaril.SSA.AssertionPowerset` |
|---|---|
| §6.1, M1 | [`Beh`, `ret`, `seq`](AssertionPowerset/Defs.lean), [`contMonad`, `seq_mono`, `seq_iSup_left`, `seq_iSup_right`, `seq_bot_iff`](AssertionPowerset/Thms.lean) |
| §6.4, M2 | [`strongElgot`, `ext_seq`](AssertionPowerset/Strong/Thms.lean) instantiate Definition 1.8 of `notes/proofs.md`. [`iter_eq_dagger`, `dagger_le`, `dagger_fault`, `sound_lab`](AssertionPowerset/Iteration/Thms.lean) relate the indexed model to the same loop. |
| §§6.3, 6.5, M3–4 | [`Triple`, `Agree`, `Equal`](AssertionPowerset/Framed/Defs.lean), [`star_wand`, `agree_iff`, `triple_seq`, `agree_seq`, `equal_frame`, `equal_iff_tests`](AssertionPowerset/Framed/Thms.lean) |
| M5–6 | [`triple_dagger`, `equal_dagger`, `simulation`, `equal_simulation`, `simulation_needs_safety`](AssertionPowerset/Simulation/Thms.lean) |

The order admits all suprema. Bind preserves arbitrary suprema on the left
and nonempty ones on the right. In particular, sequencing with divergence
on the right diverges precisely where the first computation is safe.

## Frames and simulation

`SSA.SepAlg.Join h g w` means that the owned heap and the frame compose
to the whole heap. The triple quantifies over **every** frame and preserves
that very frame in every result. Agreement quantifies over all such extensions.
Refined equality also checks the triple on both sides. The extensionality
test uses ordinary demonic weakest preconditions on each whole heap
and complements of singletons as postconditions.

For M6 the two finite approximants agree after transport at every depth.
At depth zero this uses safety of the simulation on the invariant and
all its extensions. The step uses the commuting square and closure of
the first invariant. Taking suprema preserves the equation. The proof
permits nondeterministic simulations and heap changes. Observing divergence
as an additional outcome would change the argument. The counterexample
uses a self-loop and an everywhere-faulting simulation.

These modules give a semantic interpretation and validate the original
λ_lab equations. The extensionality lemma concerns already typed
behaviours. It supplies neither a primitive specification nor a derivation
of typing. No assumption of typing completeness enters these proofs.

## Check

```sh
make check CHECK_TARGETS="+Silmaril.SSA.AssertionPowerset.Strong.Thms +Silmaril.SSA.AssertionPowerset.Simulation.Thms"
```
