# Sail memory scheduling for LambdaSSA

This is a new Silmaril development. Neel Krishnaswami's *ssa-v2*
(`80df7eaef18731316a51ccf036a32b6eb662b033`) motivates the comparison
with intrinsically typed SSA. The block and evaluator here are the existing
Silmaril [Sail dialect](../Defs.lean) and
[Isotope LambdaSSA](../../../../../SSA/Isotope/LambdaSSA/Defs.lean).
These scheduling proofs are independent of the port of Krishnaswami's
calculus. [The port notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md)
records its provenance. The [tiny x86 V2 adapter](../../X86/Bridge/Defs.lean)
provides request metadata, byte conversions and the original handlers.

## Contract

Import `Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms`.
Names below are in that module's parent namespace.

* `call_iff` factors the original deterministic `instrMem` through a
  successful typed request, reply and result. `load_iff` and `store_iff`
  identify the bytes for ordinary access descriptors.
* `schedule_iff` projects an actual `Control.Program.interleave` schedule
  to LambdaSSA evaluations. Conversely it reconstructs a schedule in exactly
  the given event order. Each thread consumes its whole filtered word using
  `Tm.Eval` on `MemBlock.toLambdaSSA`. Every other thread retains its
  environment at that step.
* `sc_iff` and `tso_iff` factor complete handler runs into those evaluations
  and one machine execution on the global word. TSO starts empty and permits
  arbitrary final buffers. `sc_to_drained_tso` uses `Visible.of_sc` with
  empty buffers at both ends.
* `SB.wellTyped`, `SB.tso_allowed` and `SB.sc_forbidden` separate the
  semantics even on return values alone. Both threads store one, then load
  the other's location and yield the result. TSO returns two zeros and
  drains both writes. SC cannot return two zeros on any interleaving.

The common observation fixes the initial partial byte heap, the finite ordered
list of thread-labelled address/data events, every thread's returned value
and the final heap. Private ticks and the timing of propagation are hidden.
No fairness or fork/join synchronization is assumed. A fence is MFENCE and
requires an empty local FIFO on TSO. Accesses are single bytes, without
tearing, RMW, capability tags or instruction fetch. A V2 address is converted
from 64 bits to a natural number. Stores may map previously absent bytes.
Aborts, malformed operands, LFENCE and SFENCE have no successful observation.
Yield uses the total supplied environment. The equivalences require no typing
hypothesis. Use `MemBlock.toLambdaSSA_hasType` separately to enforce typing.

## Check

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms
```
