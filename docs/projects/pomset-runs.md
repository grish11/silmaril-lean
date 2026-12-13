# Machine executions of labelled pomsets

The [machine interface](../../Silmaril/Machine/PomsetRun/Defs.lean) uses the
[shared pomset core](pomset-core.md). A model supplies a CSLib labelled
transition system, an action-to-label map and an action-to-output-list map.
One action consumes one occurrence, even if it emits nothing. Labels may
coincide. No independence or commutation of transitions is assumed.

## Finite executions

`Runs M P s actions t` requires a bijection from positions to occurrences
that respects every strict edge and matches the labels of the action word.
The **same word** takes the machine from `s` to `t`. `Accepts` retains the
endpoints and concatenated outputs. `Executable` asks whether some output
and endpoint exist from the given state. These are propositions. They require
neither a decision procedure nor a terminal state.

The [generic laws](../../Silmaril/Machine/PomsetRun/Thms.lean) give the
following comparisons.

* `observed_iff_exists` recovers exactly [Trace.Runs](../../Silmaril/Machine/Trace.lean)
  for the projected step by quantifying over pomsets. Completeness builds a
  chain of actual occurrences. `trace_iff_exists` works for any list-emitting
  step, with one occurrence per batch.
* `accepts_ofList_iff` fixes the label word of a chain. `accepts_concat_iff`
  splits an execution and its output at the occurrence boundary.
* Isomorphism preserves and reflects acceptance. Refinement adds edges,
  so an execution of the stronger order works for the weaker one.

A projected word alone gives neither the original partial order nor the
positions of silent actions. Even on a fixed order, one successful schedule
does not imply that all schedules run.
[PwT realization](systems/pwt-observations.md#from-a-word-to-a-machine-run)
adds well-formedness and joint possibility to `Accepts` on the named
model’s occurrence order.

## Word-granular memory

The [adapters](../../Silmaril/X86/MemoryModel/PomsetRun/Defs.lean) and
[theorems](../../Silmaril/X86/MemoryModel/PomsetRun/Thms.lean) use the
[SC and FIFO heap machines](../../Silmaril/X86/MemoryModel/Tso/Defs.lean).
`mtr_iff_execution` identifies CSLib paths with `Memory.Execution`.

| Model | Occurrences | Output |
| --- | --- | --- |
| `sc` | SC instructions with thread IDs | Every load, store and fence |
| `scProgram` | Paper actions matched by `eventAct` | SC instructions with IDs, including fences matched to skip |
| `weakTso` | Visible instructions with finite flushes before and after | Every instruction, including a fence whose issuing buffer must be empty at the fence |
| `fifo` | Thread-tagged paper actions | Reads emit loads, buffered writes emit stores, global writes flush the FIFO head silently, skips stutter silently |

* `scRuns_iff` recovers the [program denotation](../../Silmaril/X86/MemoryModel/SparcTsoSC/ProgramOrder/Defs.lean)
  by ranging over `Cmd.ppo` and final heaps. Thread IDs are unconstrained by
  the paper labels. `scProgram_consistent_iff` tests `TsoConsistent` only
  on the chosen SC extension of program order. A general TSO order can
  [violate that extension](../../Silmaril/X86/MemoryModel/SparcTsoSC/Concurrent/Thms.lean).
* SC embeds into weak TSO with empty buffers at each matched boundary,
  for finite runs and for a single ω schedule. Store buffering refutes
  the converse.
* `fifo_iff` checks per-thread FIFO runs, shared reads and the final
  memory on one tagged linearization. `fifo_pt_iff` fixes a thread,
  a command without parallel composition, the initial buffer and a
  linearization of its buffered denotation. Shared reads then characterize
  existence of the final state.
* `fifo_exists_iff` compares projections across **all** tagged pomsets
  with fence-free weak executions followed by finite flushes. For nonempty
  output the last weak step absorbs these flushes. For empty output a
  flush can change memory while the empty weak execution preserves it.
  Completeness chooses a fresh chain and gives no membership in a specified
  command denotation. The [fenced language](../../Silmaril/Semantics/SparcTso/Fence/Defs.lean)
  drains the buffer and uses skip. That label alone cannot recover a fence.

The paper's [finite footprint execution](../../Silmaril/Semantics/SparcTso/Execution/Defs.lean)
uses a different witness. `exec_iff_footprintTrace` retains a list of
occurrences with no foreign writes and a zero-buffer footstep for that list.
It retains the finite initial state's extension of the footstep precondition
and the final update. Forgetting the output recovers `Exec` exactly.
`footprintTrace_linearization` extracts a label linearization. A word
without its footprint witness is insufficient. `exec_of_fifo_ptso` gives
endpoint soundness for a nonempty linear single-thread denotation from empty
buffers on a finite covering domain. A footprint write step can
[violate FIFO order](../../Silmaril/X86/MemoryModel/SparcTsoFifoFootprint/Thms.lean)
because the abstract buffer records counts and latest values per location.

## Infinite executions and finite observations

`PrefixAccepts` ranges over induced finite downsets in any carrier.
`OmegaRun` instead requires a single bijection from ℕ to the occurrences,
an action stream and a state path with every transition enabled.
`omega_schedule_iff` proves that such a bijection respecting the edges
exists exactly for **countably infinite carriers with finite strict past
at every occurrence**. In the reverse direction, number the occurrences,
rank each by the maximum number in its inclusive past plus that past's
cardinality, break ties with the occurrence number and enumerate the
resulting infinite subset of ℕ in order.

Surjectivity excludes starvation of occurrences in the given pomset.
It provides no fairness for enabled alternatives, pending stores or threads
outside that schedule. A skip stutter counts as a step of the tagged model.
An infinite run of skips gives no evidence of infinitely many hardware steps.

`OmegaRun.initial` executes precisely the first n occurrences with the
original action word and boundary states. `OmegaRun.diverges` gives an
[actual erased path](../../Silmaril/Foundations/InfiniteTrace.lean).
`observed_path_iff_exists` preserves a specified state sequence and every
output batch in both directions when the pomset is existentially quantified.

`OmegaRun.toInfRuns` packages the path as a
[labelled execution](../../Silmaril/Machine/InfTrace/Defs.lean).
The state at index i is `state i` and the batch is `M.emit (action i)`,
even on a silent step. `OmegaRun.toInfRuns_prefixEvents` identifies the
flattened first n batches with the output in `OmegaRun.prefixAccepts`.
Conversely, `exists_omegaRun` schedules a pomset along the given
`InfRuns` state path with exactly its batches. It can choose a fresh
chain, so this converse cannot identify an earlier partial order.

An infinite path can emit only finitely many observations. The
[budget counterexample](../../Silmaril/Proofs/Machine/PomsetRun/Examples.lean)
runs every initial segment of one chain from the same state with the expected
visible prefix, yet admits no infinite path. The first step chooses a finite
budget that subsequent steps exhaust.

## Remaining proof obligations

1. For a fixed schedule, investigate finite branching or compatible state
   witnesses before deriving an infinite run from finite runs. Arbitrary
   downsets need not be initial segments of a selected enumeration.
2. To classify visible outcomes, distinguish infinitely many nonempty
   batches from eventual silence. [Outcome semantics](../../Silmaril/Machine/Behaviour/Semantics.lean)
   also requires a final-state policy for finite outcomes.
3. A correspondence with [phased TSO](../../Silmaril/Semantics/SparcTso/PhasedTso/Thms.lean)
   needs compatible phase witnesses, a schedule for the flattened occurrences
   and a productivity condition. A converse for a prescribed program needs
   thread provenance and admissible flush schedules. No result here equates
   phased executions, arbitrary footprint runs or fairness with FIFO paths.

## Verification

Build the headers and the [memory counterexamples](../../Silmaril/Proofs/X86/MemoryModel/PomsetRun/Examples.lean)
along with the prefix examples.

```sh
lake build --wfail +Silmaril.Machine.PomsetRun.Thms +Silmaril.X86.MemoryModel.PomsetRun.Thms \
  +Silmaril.Proofs.Machine.PomsetRun.Examples +Silmaril.Proofs.X86.MemoryModel.PomsetRun.Examples
```

Kavanagh and Brookes, [*A Denotational Semantics for SPARC TSO*](https://arxiv.org/abs/1711.00931v4),
§§2–4.
