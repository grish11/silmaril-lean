# Finite observations of The Leaky Semicolon

A complete PwT result can describe a store of 1 followed by a load of 0
from the same cell. With initial value 0, a reads-from witness can even pass
the Cerberus base checks. **No source in the three-vertex encoding makes
that result RC11-accepted.** The theorem `stale_read` separates denotation
and linearization from memory execution.

These are Lean additions to the [pinned Coq profile](pwt.md). The general
trace correspondence and the bounded memory comparison have different scopes.
The [reads-from and fulfillment guide](pwt-fulfillment.md) adds the draft's
MCA1 result conditions and checks this comparison for each source selector.

## From event names to words

Import [Machine.PwTTrace.Thms](../../../Silmaril/Machine/PwTTrace/Thms.lean).
The [definitions](../../../Silmaril/Machine/PwTTrace/Defs.lean) use the
following full-support observation policy.

* `Schedule P word` uses a bijection from word positions to distinct names
  in P. It matches the entire action, including the thread and load value,
  and respects every strict dependency. `schedule_iff` transports the
  bijection through `P.index` in both directions to recover exactly
  [`P.core.IsLinearization word`](../../../Silmaril/Semantics/Pomset/Defs.lean).
  Equal labels can occupy different positions. Repeated entries in
  `P.events` with the same name occupy one position.
* `Joint P` requires one world agreeing with **all** load labels and
  satisfying termination and **all** event preconditions. `joint_iff`
  identifies this with consistency of their conjunction after θ substitution.
  Mutually exclusive alternatives cannot be scheduled together under this
  policy. There is no selection of an enabled subpomset or §7 extraction.
  The auxiliary READ guards are distinct from the event preconditions.
* `observes_iff` gives precisely the image of the core linearizations
  under `word.flatMap emit` when P is well formed and jointly possible.
  Each label emits zero or more observations. Hidden events still have
  positions, preconditions and dependencies. `observes_complete_iff`
  discharges the logical conditions for a complete result. Joint possibility
  alone proves no entailment over all worlds.
* `observes_equiv` respects PwT model equivalence. `StmtObserves` also
  requires a denotation derivation. Associativity, both skip identities
  and the common-suffix inclusion lift at the same result. The
  [client examples](../../../Silmaril/Proofs/Machine/PwTTrace/Examples.lean)
  recover both lengths for repeated writes (§4.4).

## From a word to a machine run

`realizes_iff` requires a CSLib path between specified states whose action
labels give the **same** linearization used for projection. `realizes_sound`
then gives both `Observes` and [`Machine.Trace.Runs`](../../../Silmaril/Machine/Trace.lean)
for the projected step. The converse from two separate witnesses fails.
With silent output, a reflexive machine run can match the output of an
impossible schedule. See the [checked example](../../../Silmaril/Proofs/Cerberus/Bmc/PwTCell/Examples.lean).

`machineModel M label emit` uses the LTS and label map of the machine
and emits `emit (label a)` on each action `a`. By `realizes_iff_accepts`,
realization is equivalent to `P.WF ∧ Joint P` together with
[generic machine acceptance](../pomset-runs.md#finite-executions) on
`P.core` with the same endpoints and output. Acceptance supplies one
action word for both the schedule and the machine path. A concrete SC or
TSO instance still needs an action interpretation, initial states and an
execution witness. No transformer simulation, fairness, infinite trace or
independence under [concurrent swaps](concurrent-traces.md) follows.
Projection to a quotient class would also forget which representative ran.

## A checked three-vertex comparison

Import [Cerberus.Bmc.PwTCell.Thms](../../../Silmaril/Cerberus/Bmc/PwTCell/Thms.lean).
The [encoding](../../../Silmaril/Cerberus/Bmc/PwTCell/Defs.lean) fixes one
ordinary thread (2), location (1), register (1), relaxed literal store
and nonexclusive relaxed load. Initial, stored and returned values
`i, v, r : Fin 256` are arbitrary specified unsigned bytes.

| Vertex | Action ID | Form | Payload | Clock | Visible |
|---|---|---|---|---|---|
| 0 | 2 | initial NA store | i | 0 | no |
| 1 | 0 | ordinary relaxed store | v | 1 | yes |
| 2 | 1 | ordinary relaxed load | r | 2 | yes |

`result_denotes` and `result_complete` prove membership and completeness
of the chosen result for **every** v and r. The store substitutes truth
for Q(cell) in the load precondition. `joint_at` exhibits a world with
initial cell i and event register 1 equal to r. No enumeration of PwT
worlds or identification of a world with a machine path is used.
The pre-execution has valuation type `Unit` and constant true guards.
The bounds apply to this family of inputs, without an SMT or C frontend.

The two ordinary IDs are unmerged. `ids_unique`, `readout_named` and
`dep_iff_po` check their identity, labels and the chosen forward edge.
The readout uses the candidate's active and visible masks, thread and
forms, plus the same scalar payloads used by the witness. Carrier order
gives the unique schedule here. The hidden initial write is active in
the full CAT universe. There are no other events, alias choices, RMWs,
fences, unspecified values or additional synchronization edges.

For the sole read, `k : Fin 3` covers every source. Nonread selectors
are immaterial. The clocks fix initial-before-ordinary coherence.
`witness_iff` and `verdict_eq` distinguish all cases.

| Source and value | Base check | Pinned RC11 classification |
|---|---|---|
| k = 1 and r = v | pass | accepted |
| k = 0 and r = i | pass | inconsistent |
| otherwise | fail | witness rejected |

The second row applies even if i = v. The load reads the earlier write
in modification order, so there is a from-read edge back to the ordinary
store. The store happens before the load. This violates irreflexivity of
hb followed by eco in the [pinned CAT program](../../../Silmaril/Cerberus/Bmc/Cat/RC11/Defs.lean).
The [proof](../../../Silmaril/Proofs/Cerberus/Bmc/PwTCell/Check.lean)
shows that the CAT environment after the base checks is independent of
the byte values. Kernel reduction classifies both remaining selectors
using [`ConcreteRC11.run`](../compilers/cerberus-bmc-concrete-rc11.md).
Acceptance requires consistency and no reported UB pairs.

`accepted_readout_iff` equates existence of an accepted selector with
the requested projected readout to realization of this **fixed result**
under the single-cell policy. A store replaces the byte and a load returns
the current byte. The final byte v comes from this policy. The comparison
does not classify all denotations of the statement, other memory policies
or arbitrary candidates. In general PwT dependencies can differ from
program order, and coalescing can destroy the ordinary-ID bijection.
The counterexample concerns the Coq membership rules before RF and
fulfillment. It makes no claim about the paper's full executions or PwTer.

The optional [`v2_pair`](../../../Silmaril/Cerberus/Bmc/PwTCell/V2/Thms.lean)
uses the [typed completion interface](../../../Silmaril/Cerberus/Bmc/ConcreteRC11/V2/Thms.lean).
The two one-byte, zero-tag commands share an address and space. The caller
must identify that address with the cell, exclude nonordinary accesses
(including RMW halves) through the gate, and supply the successful reply.
The theorem matches the annotated events and specializes acceptance to
the actual payload bytes. It derives neither the relaxed annotation nor
execution of the commands.

## Reproduce

```sh
lake build --wfail +Silmaril.Machine.PwTTrace.Thms +Silmaril.Cerberus.Bmc.PwTCell.V2.Thms \
  +Silmaril.Proofs.Machine.PwTTrace.Examples +Silmaril.Proofs.Cerberus.Bmc.PwTCell.Examples
lake env leanchecker --fresh Silmaril.Proofs.Machine.PwTTrace.Examples
lake env leanchecker --fresh Silmaril.Proofs.Cerberus.Bmc.PwTCell.Examples
```
