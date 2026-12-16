# Read-only invariance on SC pool runs

**Neel Krishnaswami** developed *ssa-v2*, its SC pool semantics and the
read-only effect used here. These are new Silmaril proofs for the open
`roInv` clause in his `notes/concurrent/invariant-safety.md` §4 (K3),
revision `1df3cb17934d33043540b19d20eeca6dc938c1b3`. The
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) records the original
pin, permission and third-party credits. The imported proofs and interfaces
are unchanged.

## How a return on a run determines a segment exit

A [pool triple](krishnaswami-validity.md) quantifies over environments,
starting states and all reachable states. The [segment
interface](../../../Silmaril/SSA/Krishnaswami/Thread/Ends/Defs.lean)
describes ends of the first segment of one tree. `M.EndsIn Q D c p.1`
says that every such end is a return satisfying `Q`. It rules out an end
at a thread instruction, including `stop`. It does not require an end.

Start the pool of one thread with part `p` and at least the names `D`.
On any finite run, every outbox entry belongs to that thread. If it
contains `(x, r)` at pool knowledge `D'`, then

* `r.2 = p.2` (the thread tokens),
* there is a set `K` with `D ⊆ K ⊆ D'`,
* `M.SegEnd D (Tree.cut c) p.1 K (Sum.inl x) r.1` and `(x, r.1) ∈ Q K`.

The [proof](../../../Silmaril/Proofs/SSA/RunInvariance/Segment.lean)
maintains the remaining segment specification at each live entry and the
return clause at each outbox entry. A base action supplies both joins and
the freshness needed for a segment step. The pool learns at least the names
that step adds. An environment move leaves the live threads unchanged and
can remove outbox entries. The argument needs neither tree safety nor a
validity premise to identify the exit.

## Using the result

All names below are in `SSA.RunInvariance`. The [public
header](../../../Silmaril/SSA/RunInvariance/Thms.lean) imports these APIs.

| Header | Theorem | Conclusion |
| --- | --- | --- |
| [Segment](../../../Silmaril/SSA/RunInvariance/Segment/Thms.lean) | `reach_out_segEnd` | Extract the thread id, tokens and segment witness from reachability. |
| | `validRuns_segment` | Add that witness to an arbitrary `Pool.ValidRuns` triple. Keep its original post at `D'` and its stop predicate. |
| | `validRuns_of_ends` | For monotone `Q`, add `Q D'` and token equality using `Machine.endsPost`. |
| [ReadOnly](../../../Silmaril/SSA/RunInvariance/ReadOnly/Thms.lean) | `validRuns_ro` | With `EffAt Es .ro L γ D c q` and `supp q.1 ⊆ D`, add `r = q.1`, `q ∈ L.at γ x` and `(L.fx x).ro`. |
| | `validRuns_ro_frame` | With W1, empty stop predicate and `Join q.1 f pf`, the framed result restores `pf`. The original post holds on `(x, q.1)`. |

The original return and stop predicates may depend arbitrarily on known
names. A separate segment predicate can depend on names too. Even a bare
return ends its segment at `D` while the pool may start with more names.
Use the witness at `K` unless the added fact persists at `D'`.

## Reproduce

The [client](../../../tests/ssa/run-invariance/Client.lean) uses only the
public header. The [audit](../../../tests/ssa/run-invariance/Audit.lean)
checks every declaration in both module trees and follows its transitive
dependencies through private proof bodies.

```sh
lake build --wfail +Silmaril.SSA.RunInvariance.Thms
lake env lean -DwarningAsError=true tests/ssa/run-invariance/Client.lean
lake env lean -DwarningAsError=true tests/ssa/run-invariance/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.RunInvariance.Thms
make check CHECK_TARGETS=+Silmaril.SSA.RunInvariance.Thms
```
