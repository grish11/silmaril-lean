# Byte ownership from Neel Krishnaswami’s concurrent separation logic

Neel Krishnaswami wrote *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md).
The byte interpretation and results here are new Silmaril proofs.
They use the original standard heap, annotated pool and erased scheduler.

## The result

At a source cut, each live byte of a running thread, stopped child or
free lock has that slot’s permission. One initial assignment suffices
for **all** feasible paths from the cut. Neither thread confinement
for the whole run nor a common protecting mutex is required. Each
successful spawn, join, acquire or release can transfer a different
subset of bytes. A finish acknowledgement leaves permissions unchanged.

[The public theorems](Thms.lean) apply to `InfiniteScheduler.raw`,
which guesses replies and has **no permission check**. [Definitions](Defs.lean)
package the three existing memory relations without changing them.

| Source or comparison | Evidence and conditions |
| --- | --- |
| `notes/concurrent/proofs-safety.md` K2, `lean/SSA/Thread/PoolClosed4.lean` | `of_source` takes `Pool.Rel` with bounds on known names, pool support and heap support. Its separating product makes `Accounts` consistent. `of_certified` extracts this evidence from any `RAModelBridge.Certified` cut. Both require exact numeric agreement with the Sail bytes. |
| `lean/SSA/Conc/Rules.lean`, `lean/SSA/Std/Thr.lean` | `typed_region` and `typed_label` take arbitrary standard partial CSL derivations. Supply the interpreted precondition, reserved input names, frame split, well-formed memory and initial visibility of the owned part. See [admissible starts](../../../../../SSA/SeparationInstitution/ReleaseAcquire/Defs.lean). |
| `notes/concurrent/model.md` §5.5 | `annotate_offer` handles any visible turn. Safety with the **empty heap frame** forces the offered address into the issuer’s part. A feasible reply preserves the relation with the actual frame. Join can first move a child at stop into its table entry, retaining its channel. |
| [Mixed scheduler](../MixedScheduler/README.md) | `annotate_prefix` lifts a feasible raw schedule. `offered_permissions` includes an extra tentative request. Use `MixedScheduler.overlap_hb` even for two reads. `no_fault` and `program_drf` exclude a reachable first racing offer under either policy on all three bases. |
| [Infinite scheduler](../InfiniteScheduler/README.md) | `annotate_stream` extends a single assignment on the given machine stream. `raw_iff` characterizes infinite runs by owned SC runs. `raw_iff_sc` compares the raw bases with the very same ticks, states and replies. |

### Why weak-prefix reasoning works

The next offer gets a permission **before** replaying the longer
prefix. Thus the longer prefix passes the conflict monitor. RA replay
uses this fact, and TSO replay uses the unique owner’s overlay.
Determinism of SC for a given word fixes the preceding cut. The last
SC step therefore preserves the source invariant. For an offer at
which the monitor might fault, the accepted prefix alone must have
a memory execution. Even an impossible final reply cannot trigger
race UB. No race-free prefix is assumed. `ra_iff_sc` preserves final
bytes, and `tso_iff_sc` does so with empty final buffers.

### Scope

- `Static` uses the source `Machine.Acts` predicate on every remaining
  erased tree, under all replies. It excludes lock creation and
  destruction. These are private ticks with **no** synchronization edge
  in this protocol. Use `static_init` for one initial tree. Existing
  locks, multiple threads, loops and changing ownership are allowed.
- The raw adapter offers successful one-byte loads and stores at
  representable addresses, one-shot fork/finish/join and nonrecursive
  mutex operations. It has protocol readiness checks. Allocation, free,
  detach, ghost actions, wide or atomic accesses and fences have no
  visible turn here. The correspondence covers runs of the adapter.
  Source code outside its vocabulary may have no continuation in it.
- Permissions are exclusive, including for reads. The frame, unused
  results and absent bytes need no assigned source slot. An arbitrary
  assignment there cannot authorize an absent source cell. This is
  the pinned heap, distinct from the [fractional byte algebra](../../../../../SSA/RangeCSL/README.md).
- Race freedom gives no termination, fairness, freedom from blocking,
  or assertion that every source execution has a Sail encoding. The
  comparisons start with fresh Sail histories or empty buffers. They
  do not compare timestamps or the later RAV machine.

## Public client

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Thms

open Silmaril.Machine.MemInterface.V2.Sail
open RangeOwnership RaceUB InfiniteScheduler
open Silmaril.X86.MemoryModel.Tso

example {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat}
    {c : MixedScheduler.Source X} {m : Mem} (cert : SSA.RAModelBridge.Certified root c)
    (bytes : SchedulerRA.agrees m c.mem.heap) (locks : Static (MixedScheduler.site c))
    (w : Protocol.World Nat) :
    ¬ Fault (Protocol.schedule (raw root)) id .conflict MixedScheduler.buffered
      (MixedScheduler.site c, w) (xembed m) :=
  RangeOwnership.program_drf cert bytes locks w .conflict .tso

#print axioms RangeOwnership.offered_permissions
#print axioms RangeOwnership.raw_iff
```

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Thms
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Thms
```

## Split ranges and a fork/join client

For a **block** inside an arbitrary program, `block_permissions`
needs `At`, a list of actual visible `MixedScheduler.Issue` steps,
and an SC execution with the same replies. It requires no `Static`
check on the trees outside the block. `realize` adds the protocol
readiness and addressability checks and constructs a raw schedule
and a checked schedule for every base and policy. This block result
alone cannot exclude a race across other, private turns.

[Bytes](Bytes/Thms.lean) uses the points-to formulas of
`lean/SSA/Std/Fml.lean`. Give `Bytes.body l v d n` a family of
pure location terms `l`, a byte view `v` indexed by absolute address,
and the interval `[d,d+n)`. Apply `.fml k` to supply a precise
source formula at level `k`.

- `split` and `singleton` rewrite the source assertions, so the
  parts can appear in separate fork preconditions or lock invariants.
  The terms still rename with the environment. No equivariance of
  arithmetic on names is assumed.
- `Resolved` says each term in the interval denotes the indicated
  numeric address **at this input**. Under it, `meaning` characterizes
  the exact standard heap and empty tokens. `whole` compares its
  values to the full-share `RangeCSL.slice` projection. The result
  does not embed fractional readers into the standard heap.
- `adjacent` joins the concrete heaps. `nonalias` excludes overlap
  of separate nonempty ranges. `store_frame` constructs a real
  standard write and preserves the frame. `permission` extracts
  permissions on an entire subrange of an accounted slot.

[Adjacent](Adjacent/Thms.lean) extends the idea of
Krishnaswami’s `Std.child1` in `lean/SSA/Std/Example.lean`.
The [two-input program](Adjacent/Defs.lean) starts from two zero
bytes. Its derivation `derived` uses the source partial or total
rules. `pre_range` identifies the precondition with a split range
and the root obligation. `pre_disjoint` rules out aliased inputs.
`certified` obtains the pool witness from the partial derivation.

| Turn | Ownership and observable effect |
| --- | --- |
| Spawn child `a+2` | Give it byte `a`. Keep byte `a+1` and the join handle. |
| Two writes, either order | Child stores 1, parent stores 2. `separated` checks disjoint footprints and absence of a happens-before edge between the adjacent writes. |
| Finish and join | Collect the child's cell. `read_ordered` orders its store before the parent’s load through join. |
| Read and exit | Return 1 with both updated cells. `exits` preserves the word, return and heap in the RA bridge and the original scheduler. |

`drf` quantifies over **all** feasible prefixes and tentative final
offers. Independently, `runs` witnesses **both** orders for every pair
with `a+1 < 2^64`. This condition ensures each request can be issued.
No lock, hand-written permission sequence or race premise is used.

```lean
module
import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Thms

open Silmaril.Machine.MemInterface.V2.Sail
open RangeOwnership RaceUB InfiniteScheduler

example (p : Policy) (b : RaceLadder.Model) :
    ¬ Fault (Protocol.schedule (raw 0)) id p (RangeOwnership.step b)
      (Adjacent.initial 8) (origin b (Adjacent.bytes 8)) :=
  Adjacent.drf 8 p b

example (first : Bool) :
    ∃ B d, MixedScheduler.Path 0 (Adjacent.source 8) (Adjacent.word 8 first) B d ∧
      SchedulerRA.agrees (Adjacent.result 8) d.mem.heap ∧
      SSA.RAModelBridge.Exits 0 (Adjacent.source 8) B (.num 1) d ∧
      (SSA.Std.model Nat).Mt.withSched.Exits (SSA.run (Adjacent.source 8).pool)
        (Adjacent.heap 8) B (.num 1) d.mem.heap :=
  Adjacent.exits 8 first (by decide)

#print axioms Bytes.permission
#print axioms Adjacent.derived
```

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Thms
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Thms
```
