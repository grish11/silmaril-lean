# LPS machine adapters

[Adapter.Defs](../Silmaril/Process/LPS/Adapter/Defs.lean) imports the
[flat interface](../Silmaril/Process/LPS/Isa.lean) and defines `UserIsa.Parts S`.
The [x86](../Silmaril/Process/LPS/Machines/X86.lean) and
[RV64](../Silmaril/Process/LPS/Machines/RiscVLPS.lean) adapters build parts
from their machine operations. `Parts.toUserIsa` supplies the flat record to
[Run](../Silmaril/Process/LPS/Run.lean). The runner depends only on the flat interface.

| Part | Responsibility |
| --- | --- |
| `Execution S` | Step, including retirement, trap recognition, faults, unmodeled outcomes, ordered access ranges and the reporting flag |
| `Memory S` | Readable and writable syscall views and application of memory effects |
| `SyscallABI S` | Pending number, arguments, architectural result and trap continuation |
| `Launch S` | Install the supplied image and stack, test entry fetchability and select the kernel address boundary |

## Agreement required

The common index `S` rules out mismatched state types. It cannot tell whether
two parts agree on the meaning of a register, a trap or a memory address.

* The step must leave the trap that the ABI expects, with numbers matching
  the separately selected syscall table. For a returning call the runner
  accounts for syscall accesses, installs registers, applies memory effects,
  then advances past the trap. The register update must preserve memory and
  the memory update must preserve registers and the pending slot. Native
  x86 samples the original arguments for `ARCH_SET_FS`. Exit skips these updates.
* The launch image, instruction accesses, syscall views and copies must refer
  to the same memory. `accountStep` charges lazy pages from the step's report.
  Native x86 keeps the consumed fetch followed by successful data spans.
  Legacy x86 reports nothing and declines instructions with lazy mappings.
  RV64 forwards the literal data ranges, including the empty report for ECALL.
* PC, flags and FP state stay in the machine. The ABI uses its architecture's
  continuation. [Launch bounds](../Silmaril/Process/LPS/Architecture.lean),
  `EntryStackBuilder`, [x86 auxv](../Silmaril/Process/LPS/Machines/X86Launch.lean)
  and the [wire platform](../Silmaril/Process/LPS/Machines/X86Wire.lean) remain
  separate. Literal RV64 and legacy x86 keep the Sv48 gate at every input width.

## What Lean checks

`Machines.x86Ext_recompose`, `x86ExtNative_recompose` and
`riscvLps_recompose` prove equality of whole adapters with the flat
specifications, including their joint effects. This preserves the runner
judgments even with lazy mappings. To factor another flat adapter, supply
both updates to `UserIsa.toParts` and prove their composition agrees with
its joint effect (`toParts_toUserIsa`).

Both `admits_prefix` theorems witness every nonempty prefix of `hello\n`
with no refusals, a return equal to its byte count and exit 0 with the
initial filesystem. [WriteHello](../Silmaril/Process/LPS/Probes/WriteHello.lean)
uses the pinned x86 ELF, records both calls and retains its universal
`exec` and `sound` results. [RVWriteHello](../Silmaril/Process/LPS/Probes/RVWriteHello/Thms.lean)
uses a bare RX segment and an empty stack block. Its trace exposes a0 before
the program overwrites it. An RV64 ELF observation and universal trace proof
remain open. These checks establish neither Linux conformance nor interchangeability
of memory implementations or ISA extensions.

```sh
lake build --wfail +Silmaril.Process.LPS.Probes.WriteHello \
  +Silmaril.Process.LPS.Probes.RVWriteHello.Thms +Silmaril.Process.LPS.Machines.RiscVLPSFpuRun
lake env leanchecker --fresh Silmaril.Process.LPS.Probes.WriteHello
lake env leanchecker --fresh Silmaril.Process.LPS.Probes.RVWriteHello.Thms
make process-check CHECK_TARGETS=Silmaril.Process.Thms
```
