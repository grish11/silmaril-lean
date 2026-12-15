# WHILE over Sail V2 memory

Import `Silmaril.Machine.MemInterface.V2.Sail.Observation.Thms` and open
`Silmaril.Machine.MemInterface.V2.Sail`. Fix a backend, address map, initial state and view.
`Observation.handler` and `Observation.machine` then have type
`PProgram ι UInt8 K → Set O`, suitable for a fixed-signature WHILE model.
The handler runs the lowered program. The machine checks the same schedule
independently against control and memory. `Observation.handler_eq_machine`
proves equality of these functions for **any filter and projection on the
same witness**. `Observation.sequential` precomposes with `Cmd.toPar`.

In `Observation`, choose `sc` or `tso` for `K = X86FenceKind`, and `noFenceSC`
or `noFenceTSO` for `K = PEmpty`. The [drained word model](Observation/Tests.lean)
uses `.instructions (fun _ s => ∀ t, s.buffer t = []) (fun es _ => es)`
to return the visible words of completed runs with empty final FIFOs.

## Source and execution

- The shared [syntax](../../../../Semantics/While/Syntax/Defs.lean),
  [expressions](../../../../Semantics/While/Expressions/Defs.lean) and
  [quotation](../../../../Semantics/While/Quotation/Defs.lean) supply
  sequential `Program` and parallel `PProgram`. An `.extra k` leaf issues
  a V2 barrier. `ByteWhile.Layout`
  specifies the address map, address space and read/write descriptors.
  `ByteWhile.x86` takes `ι → BitVec 64`. Different names may alias.
- Each variable occurrence reads one shared `UInt8`. On success, binary
  operands evaluate left to right, including both sides of Boolean
  connectives. Assignment evaluates its right side before a separate store.
  Intermediate results stay in the continuation. Each request can interleave.
- Bind sequences requests. `While.next` re-evaluates a loop guard each
  iteration and schedules one branch at a time. From root `[]`, left and
  right children append `false` and `true` to the thread path. Reusing a
  path reuses its FIFO. The parent resumes when both children reach skip.
  Fork and join add no fence or flush.
- `Control.Observes` admits successful standalone reads and writes of any
  byte count with zero capability tags, plus MFENCE. Byte WHILE uses one
  byte. The [V2 bridge](../X86/Bridge/Defs.lean) can report a hole in memory
  (SC) or the thread's read view (TSO). There is no implicit zero. An error
  reply yields `none` and blocks that branch. Aborts have no successful
  transition. Tagged accesses, fetches, atomic/RMW operations, LFENCE and
  SFENCE are unsupported by the bridge.
- In the [byte machine](../../../../X86/MemoryModel/Tso/Defs.lean), SC stores
  update memory immediately. TSO stores enqueue and loads can
  forward from the issuing FIFO. `XWeakStep` permits finite flushes around
  an instruction. MFENCE requires the issuing FIFO empty at the instruction.
  Independent `XFlush` steps can propagate writes even after control stops.

## Observations and limits

| View | What the filter and projection receive |
|---|---|
| `.finitePrefix` | Full finite schedule and residual control/memory. Includes the empty prefix. No extension to completion is required. |
| `.complete` | Full finite schedule and final memory, with control at skip. TSO buffers may still be pending. |
| `.instructions` | Complete run with visible instruction word and final memory. |
| `.infinite` | One initialized, coherent schedule and state stream. An infinite silent suffix is allowed. |

Full schedules retain private thread ticks, instruction events and independent
propagation ticks. A propagation tick omits the flushing thread. Flushes
inside a weak step are hidden. `Visible.events` also hides private and
propagation ticks, retaining instruction order, threads, addresses, bytes
(including load replies) and fences.

- **Empty TSO word.** `Visible.tso_iff` allows trailing `XFlushes` because
  pending writes can propagate with no instruction. `tso_execution_iff`
  needs no extra witness when the word is nonempty or all initial FIFOs
  are empty. Use `xembed m` at either endpoint to require empty buffers there.
- **Productive infinite runs.** Strictly increasing cuts starting at zero
  partition one full run into finite blocks of one instruction each. The
  visible equivalences sample control and memory at the cuts. A silently
  diverging suffix has no such partition. Fairness, termination and eventual
  drainage are not guaranteed.

## Theorem map

Every header below has the prefix `Silmaril.Machine.MemInterface.V2.Sail.`.
Each topic also has `.Defs` and `.Tests` modules.

| Header | Entry points |
|---|---|
| [Control.Thms](Control/Thms.lean) | `sc_factors`, `tso_factors`, `noFence_sc`, `noFence_tso` with `Factors.finite` or `Factors.infinite` compare full schedules. |
| [While.Thms](While/Thms.lean) | `translate_lower`, `finite_translate`, `complete_translate`, `infinite_translate` transport trees and executions along interface morphisms. |
| [ByteWhile.Thms](ByteWhile/Thms.lean) | `parallel_map`, `sequential_map` commute lowering with fence renaming. `sc_complete`, `tso_complete` check termination on a given schedule. |
| [Visible.Thms](Visible/Thms.lean) | `sc_iff`, `tso_iff`, `sc_productive`, `tso_productive` give both directions at instruction granularity. `of_sc` embeds finite SC runs in TSO. |
| [Observation.Thms](Observation/Thms.lean) | `handler_eq_machine`, `sequential_eq`, `mem_instructions`. `noFenceSC_complete` and `noFenceTSO_complete` restrict the full model along the initial fence-kind inclusion. No barrier is erased. |
| [StoreBuffering.Thms](StoreBuffering/Thms.lean) | `strict` separates completed SC and drained TSO outcomes from zero memory and empty FIFOs. Only load replies are observed. TSO admits `[0, 0]` and SC excludes it on every schedule. |

## Reproduce the checks

Run in Bash from the repository root with the pinned toolchain. The Make
override selects six test roots and their dependencies. Fresh replay checks
each import closure. Review the printed theorem dependencies against
[policy.toml](../../../../../policy.toml). Only `propext`, `Classical.choice`
and `Quot.sound` are expected.

```bash
set -eu
base=Silmaril.Machine.MemInterface.V2.Sail
topics=(Control While ByteWhile Visible Observation StoreBuffering)
targets=()
for t in "${topics[@]}"; do targets+=("+$base.$t.Tests"); done
make check CHECK_TARGETS="${targets[*]}"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for t in "${topics[@]}"; do
  lake env leanchecker --fresh "$base.$t.Tests"
  echo "import $base.$t.Thms" >> "$tmp/Audit.lean"
done
for t in "${topics[@]}"; do
  awk -v ns="$base.$t" '$1 == "theorem" {print "#print axioms " ns "." $2}' \
    "Silmaril/Machine/MemInterface/V2/Sail/$t/Thms.lean" >> "$tmp/Audit.lean"
done
lake env lean -DwarningAsError=true "$tmp/Audit.lean"
```
