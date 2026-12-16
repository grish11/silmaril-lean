# Parallel and spawn laws for Neel Krishnaswami’s *ssa-v2*

Neel Krishnaswami designed the calculus and proved the original scheduler
and machine theorems. See the [attribution and licenses](../../../NOTICES/KrishnaswamiSSA/README.md).
This topic adds proofs and corrections outside the pinned port. The reference
is `notes/lab-assertions-par.md` at revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, note blob
`c69f0b598612f8c7d4cdfe73ff9b87269fed683b`. The underlying modules are
`lean/SSA/Par/{Interleave,Race,Spawn,ChRace,ChSpawn,Joined}.lean`.
The tree argument follows Krishnaswami’s proof of `Sched.race_bind`.

Import [Thms](Thms.lean) and open `Silmaril.SSA.SpawnLaws`.
Build with `lake build --wfail +Silmaril.SSA.SpawnLaws.Thms`.

## Two threads

| Note | Additional declaration | Observation |
|---|---|---|
| §§2, 10.3 | `rename_exit`, `joint_of_apart`, `rename_div_iff` | Global avoidance preserves exit classes and possible divergence. |
| §§10.3, 10.5–6 | `faults_inter_iff`, `faults_race_iff`, `faults_close_spawn_iff` | A fault is reachable exactly when the corresponding pool can fault. |
| §§10.5–6 | `exitsTo_race_iff`, `exitsTo_close_spawn_iff` | Nominal exits include the residual child until it is resumed. |
| §§10.5–6 | `finish_race`, `close_spawn_inter` | Resuming a finitely supported child gives the entire interleaving tree. |
| §§1.5, 10.11(b) | `spawn_ro` | The leaf that transfers the child is read-only. |
| §10.4 | `inter_not_monotone` | The conjecture about the prefix order fails for both arguments. |

In the last example both threads begin at bottom. The composite starts at
a choice node. Replacing either bottom by a return skips the choice and
gives bottom. Thus Scott continuity in the prefix order fails too. The
order up to scheduler choices in §10.10 is a different relation.

`JointStep` reserves the names of the current state and **both** live
trees. `PExits` additionally avoids a global set and all earlier allocations.
`rename_exit` compares the whole result in `Res`, so fresh representatives
can differ. It uses the interleaving to reuse Krishnaswami’s single-tree
renaming theorem. A name still held by the idle thread cannot be reused.
Equivariance and no invention are needed for the stated correspondences.

Here `race` stops immediately when the right thread returns. A left fault
at or beyond that point belongs to the resumed computation. The pool
predicate can test the cutoff at the end of a prefix because a returned
thread can never step again. Fault means an action with step `none`.
A blocked action returns an empty outcome set. None of the results imposes
fairness. The spawn leaf leaves the whole state unchanged but can transfer
the entire owned part to the running child.
