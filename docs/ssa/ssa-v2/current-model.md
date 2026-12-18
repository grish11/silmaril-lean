# The current model

This guide adapts Neel Krishnaswami’s *The current model* (SSA-v2,
`1eabe0e3`) with his permission. It explains the
[Lean edition at `7f394f5c`](krishnaswami-7f394f5c.md).
**Sequential consistency (SC) gives meaning to program equations.
Release/acquire (RA) gives safety guarantees for programs running
with different views of memory.** The atomic RA theorems have a
separate set of premises.

Import [`Silmaril.SSA.Krishnaswami7f394f5c.Thms`][root] for the
declarations below. The names in the first four rows are relative to
`SSA.V7f394f5c`. The atomic theorems keep their earlier namespace.

| What do you have? | Public theorem | What do you get? |
| --- | --- | --- |
| An SC derivation or equation | [`SC.Std.CDerOn.sound_std`][sc], [`SC.Std.CEq.sound_std`][eq] | Validity and effects for a typing, or equality on runs at either equation flag. |
| An equation between regions | [`SC.Std.CEq.ctxEq_std`][ctx] | The same observable outcomes in admissible closing contexts. |
| A closed region equated to a totally typed one | [`SC.Std.CDerOn.run_tripleTotal_below_std`][below] | Total correctness on the SC scheduler under the heap and exit conditions below. |
| A standard derivation interpreted under RA | [`RAV.sound_ra_std`][ra], [`RAV.run_triple_std`][rap], [`RAV.run_tripleTotal_std`][rat] | SC equality for equations. Framed RA guarantees for closed typings. |
| A closed atomic region | [`run_triple_atomic`][atom] and [`run_triple_er_mach`][er] under `SSA.V029ee33c.RAV.Atomic.CDerOn` | Partial correctness with ghost operations or after erasing them. |

## What a judgement says

A region takes an input satisfying a precondition and can jump to
an exit label. The label type specifies what must hold at each exit.
A label term takes a parameter, so its contract applies at every
admissible input. A partial typing promises safety and a postcondition
on return. A total typing adds a termination obligation. A region
typing also gives an effect, such as read-only behavior.

An equation compares two regions or two label terms. Its Boolean
flag selects derivation rules. It is independent of the partial or
total typing mode. In the standard model both flags use the same
equality. See the [closed example using the loop rule at both flags][example].

## Sequential consistency

### Who owns the heap cell?

A program denotes a tree of possible computations. A node can call
an action, such as a read, with a continuation for each possible
answer. Fork, join and lock operations have their own nodes. A loop
can continue indefinitely. Locations, thread IDs and locks use an
infinite type of names with decidable equality. The finite set of
known names grows as computations expose new ones. Consistently
renaming fresh names preserves the meaning of a result.

A part consists of a heap fragment and tokens. The **frame** is
the extra state a computation must leave intact. On the standard
heap, parts combine only when their heap domains
are disjoint and their tokens are compatible. Tokens record rights
such as a share in a lock or a handle for joining a child. The
[instrumented pool][tbl] tracks the part of each running thread,
resources deposited at free locks and stopped children, returned
results and resources left behind after detachment. A lock invariant
describes the protected part. Its formula must be precise so that
the part can be identified within the whole.

For example, a parent puts a cell initially holding 0 under a lock
and shares the right to acquire it with a child. The child writes 1
while holding the lock. The parent reads while holding the lock,
releases it, then joins the child. If the parent acquires first it
can read 0. If the child releases first the parent can read 1.
Joining later cannot change a value already read. Each acquire
transfers the protected part to the holder. Release puts it back.

### What does an observer see?

The [open system][sys] pairs the pool with an environment that owns
the remaining resources. It takes internal thread steps and moves
involving the environment. Some moves are marked. There is no
fairness assumption. [`ValidRuns`][valid] checks every reachable state
from every compatible, fitting start. It rules out thread faults and
checks results in the outbox and the part at a permitted stop.

The [order on runs][order] requires validity on both sides and
preservation of five observations from left to right.

| Observation | What can happen? |
| --- | --- |
| `Ends` | All threads leave the pool, with a particular final pool and environment state. |
| `Covers` | The environment reaches a specified state. |
| `DivAt` | There the pool can reach a thread at bottom (undefined computation) or take internal steps forever. |
| `Infs` | A run makes infinitely many marked moves. |
| `StuckAt` | The system can deadlock there with a thread still in the pool. |

[`PoolRelRuns`][rel] requires both directions and validity at the
specified postcondition. Deadlock, divergence and fault have distinct
meanings. The order also helps define effects. Read-only behavior
is bounded by a fixed return or by divergence. [Determinacy][det]
is built from deterministic single-thread computations, sequencing and loops under the
order. Nonblocking excludes reachable deadlock at the allowed starts.

For a closed test, [`CtxEqRuns`][tests] compares `outPlus` on the
plain scheduler, where the resource annotations have been forgotten.
A possible fault gives the fault outcome. Otherwise the observation
records exits up to fresh renaming, divergence and blocking. The closing context must satisfy `HoledRuns`, and the
owned heap and disjoint frame must meet the support and join premises.
The theorem does not quantify over arbitrary untyped contexts.

### When does total mean termination?

[`TotCl`][totcl] combines validity on runs with a well-founded
argument closed under the order. When waiting on a join or a lock,
the required level must be below the current bound and every held
level. The extra obligations apply where [`HasStart`][start] holds.
A lock invariant requiring two disjoint copies of the same heap cell
[has no fitting start][no]. Even [bottom satisfies the guarded
total relation there][bot]. That example gives no terminating execution.

For the [closed total theorem][total], start with an owned heap,
empty resource tokens and an empty set of held levels at the top
bound. The precondition must hold there. The exit type must return
the corresponding obligation token together with the postcondition.
Every schedule preserves the frame, avoids faults, divergence and
blocking, and satisfies the exit contract. [An equation][below]
can transfer this conclusion from a totally typed region.

For partial correctness the route is [soundness][sc],
[`scRuns_validRuns_exit`][exit] and the generic
[`validRuns_run_triple`][pct] with its machine and support premises.
Krishnaswami reports checking the standard specialization separately.
His note adds no named Lean theorem for this composition.

## Release/acquire

### Ordinary reads and writes

A location has a history of timestamped values and the views
published with them. Each thread has a view recording how far it
has seen at each location. [Erasing the history][hist] gives the SC
heap of last values. A [current view][cur] covers the last timestamp
and the last writer’s view at each owned location. The frame can be
stale. An ordinary points-to assertion owns the whole history of
that location.

An ordinary read must have seen the last timestamp. A write or
free checks the first timestamp. A write replaces the history with
a fresh, later entry. A missing location or failed timestamp check
faults. For example, after a write at time 4, a reader still at 3
faults on an ordinary read. If the writer releases a lock and the
reader acquires it, the reader takes the pointwise maximum of its
view and the published view. [Fork and join][step] copy the parent’s
view to the child and combine views on joining the child.

### What transfers from SC?

For non-atomic RA, assertions and run validity use the erased
owned part. [Soundness][ra] reads an equation using SC
`poolEqRuns`. A [closed partial typing][rap] gives fault freedom
and a framed postcondition on RA exits from each allowed current
view. The [total theorem][rat] also excludes divergence and deadlock.
At an exit the same frame is present, the view has only grown,
and a part of the remaining memory meets the lifted postcondition.
The closed program here can still contain ghost observations.
Erasing memory histories and [erasing ghost code][ghost] are
different operations with different theorem premises.

These results give safety of each side of an equation. They do
not identify arbitrary RA executions or prove RA pool uniformity.
Krishnaswami’s [RA context theorem][rac] uses thread-by-thread
safety at the true flag with acquisition, effect-transfer and
determinacy guards. Silmaril’s separate [RA context comparison](comparisons/ra-run-contexts.md)
and [open-pool comparison](comparisons/ra-open-runs.md) specify
what an observer can see after erasure.

### Atomic operations

The atomic stage adds allocation of shared cells, compare-and-swap
(CAS), exchange and return to exclusive ownership. An [eligible
read][reads] can select a message at or after the timestamp in the
thread’s view, or the last message. A successful [CAS][cas] needs
the next timestamp to be free. A mismatch returns the observed
value and acquires the message’s view.

For example, two threads expect 0 at time 1. The first CAS writes
5 at time 2. A second CAS cannot succeed using the old 0 because
time 2 is occupied. Reading the 5 gives a mismatch and returns 5.
The [operation clauses][clauses] and [atomic invariant][inv] also
track shares, a resource predicate for each value and the resource
held for the latest message.

The atomic theorems above use thread-by-thread safety. They require
the stage specifications, a nonempty formula type, an equivariant
interpretation of resource predicates and a heap precondition with
empty atomic cells and tokens.
[`NoRo`][rule] excludes both read-only invariant rules at false.
Region and label effect transfer are excluded at both flags. Even a
total typing gives only a **partial** triple here. Neither atomic
theorem compares equations or guarantees termination. See also
[Silmaril’s independent atomic adequacy results](comparisons/atomic-stage-adequacy.md).

## Scope and sources

* [Uniformity on runs][unif] and [uniformity thread by thread][seg]
  are standard SC theorems. Generic models retain hypotheses.
  The [edition guide](krishnaswami-7f394f5c.md) explains the
  revised S4 invariant, the level restriction `¬ R false .roInvTot`
  and the inconsistent premises of the level theorem for `prog3`.
* The three examples are illustrations worked by hand. This guide
  summarizes scheduling and atomic rules. Consult the linked Lean
  types for the complete conditions, including bounds on names.
* In Krishnaswami’s note, part I §§1–5 develops the SC system,
  §§6–10 its observations and validity, and §§11–13 the standard
  results. Part II §§1–8 develops RA. Part III compares the readings
  and lists definitions and limits.
* The [notice][notice] records the note and proof pins. The
  [three-file inventory](delta-current-model.tsv) records old and new
  Git blobs and the SHA-256 of each new file. A dash means the file
  was added. The [public API checks](current.md#check-the-public-imports)
  check the 18 theorem names tagged `model-1eabe0e3` in
  [the import index](current-api.tsv) and audit their transitive axioms.

[root]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Thms.lean
[example]: ../../../tests/ssa/cumulative/RunClient.lean
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[sc]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/TotCl/Thms.lean#L39
[eq]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/TotCl/Thms.lean#L57
[ctx]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/EqPoolHolesRuns/Thms.lean#L29
[pct]: ../../../Silmaril/SSA/KrishnaswamiHereditaryEnd/Thread/PoolTripleRuns/Thms.lean#L34
[exit]: ../../../Silmaril/SSA/KrishnaswamiRAEndRuns/RA/AdequacyRuns/Thms.lean#L31
[total]: ../../../Silmaril/SSA/KrishnaswamiStartedSC/Std/TotClEnd/Thms.lean#L27
[below]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/ClosedBelow/Thms.lean#L24
[bot]: ../../../Silmaril/SSA/KrishnaswamiStartedSC/Std/TotCl/Thms.lean#L98
[no]: ../../../Silmaril/SSA/KrishnaswamiLocalEnds/Std/TotCl/Thms.lean#L67
[unif]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/UnifStd/Thms.lean#L25
[seg]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/Std/UnifStdSeg/Thms.lean#L20
[ra]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/RA/SafetyRunsTotCl/Thms.lean#L19
[rap]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/RA/AdequacyRuns/Thms.lean#L39
[rat]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/RA/AdequacyRuns/Thms.lean#L27
[ghost]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/EraseTyped/Thms.lean#L174
[rac]: ../../../Silmaril/SSA/Krishnaswami7f394f5c/RA/Adequacy/Thms.lean#L25
[atom]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/Atomic/StageSound/Thms.lean#L51
[er]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/Atomic/StageEraseRun/Thms.lean#L50
[valid]: ../../../Silmaril/SSA/KrishnaswamiValidity/Thread/PoolValid/Defs.lean#L62
[sys]: ../../../Silmaril/SSA/Krishnaswami/Thread/PoolEnv/Defs.lean#L127
[order]: ../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean#L48
[det]: ../../../Silmaril/SSA/KrishnaswamiDetRuns/Thread/EffR/Defs.lean#L26
[rel]: ../../../Silmaril/SSA/RunCong/Interface/EqPoolRuns/Defs.lean#L22
[start]: ../../../Silmaril/SSA/KrishnaswamiRunEffects/Thread/EffREnd/Defs.lean#L42
[totcl]: ../../../Silmaril/SSA/KrishnaswamiStartedTotal/Thread/PoolTotBelow/Defs.lean#L42
[tests]: ../../../Silmaril/SSA/KrishnaswamiClosedRuns/Thread/PoolAdequacyR/Defs.lean#L40
[cur]: ../../../Silmaril/SSA/KrishnaswamiDec16/RA/Cur/Defs.lean#L57
[reads]: ../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Hist/Defs.lean#L77
[step]: ../../../Silmaril/SSA/KrishnaswamiDec16/RA/Sched/Defs.lean#L121
[hist]: ../../../Silmaril/SSA/KrishnaswamiDec16/RA/Mem/Defs.lean#L80
[cas]: ../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Act/Defs.lean#L131
[rule]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/MetaRules/Defs.lean#L81
[clauses]: ../../../Silmaril/SSA/Krishnaswami9BA/RA/Atomic/Clauses/Defs.lean#L80
[inv]: ../../../Silmaril/SSA/Krishnaswami599/RA/Atomic/WorldAt/Defs.lean#L66
[tbl]: ../../../Silmaril/SSA/Krishnaswami/Thread/PoolParts/Defs.lean#L86
