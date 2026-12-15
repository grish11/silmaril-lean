# Automatic translation

Choose the input language first. Both compilers accept arbitrary lists in
their formal source syntax without per-program proofs. Unsupported behavior
can still fault when reached. The base machines count block or instruction
attempts, use first-match lookup and expose the first error without partial
state. Successful results include caller bytes and ordered memory events.

| Source | Proved execution | Physical export |
| --- | --- | --- |
| Codec.Instr | [AutoPV.IRSB.program](../AutoPV/IRSBThms.lean) equates Codec execution with extended raw IRSBs. Reverse decoding recovers the exact input on the compiler image. | [AutoPV CLI](../../../../../../tools/ghidra-varint/auto-pv/README.md) lowers the proved intermediate profile to flat PyVEX AMD64 objects, checks LibVEX syntax and runs with checked host memory and relocated terminal labels. |
| Vex.Raw.Block | [AutoVP.pcode_correct](../AutoVP/Thms.lean) equates VEX execution with allocated flat p-code in either mode. | [AutoVP CLI](../../../../../../tools/ghidra-varint/auto-vp/README.md) materializes allocated Ghidra PcodeOp objects and executes with a custom register layout, checked RAM and user operations. |

[AutoFlat.program](../AutoFlat/Thms.lean) translates arbitrary AutoVP flat
operations into an executable VEX label graph. `AutoFlat.roundTrip_correct`
composes this with AutoVP for every base VEX program, preserving the
complete result at the same fuel. The [graph ABI](../AutoFlat/README.md)
uses its own executor. This semantic round trip requires no syntax
recovery or AutoPV image check and has no stock LibVEX export guarantee.

The unconditional equalities include faults at every fuel and PC. The
[extended IRSB ABI](../AutoPV/README.md) requires its own executor.
AutoPV.Native is a separate partial, tested exporter. The
[allocation proof](../AutoVP/Thms.lean) discharges PCode.Task.allocation
for all blocks. Both physical adapters compare executions per run.
Neither adapter has a universal correctness proof.

[Thms](Thms.lean) provides `normalizedPCode` for checked normalization and
`graphPCode` for comparing allocated p-code with extended IRSBs on
graph-certified Hom pairs. The linear variants remain available. Splits may
change fuel. Hom admission restricts only this comparison. The two general
compilers target different dialects and are not mutual syntax inverses.
[Calls](../Calls/README.md) has separate continuation and linkage semantics.
Base translation does not implement that extension.

## Run

Use the linked CLI guides for JSON input, SLEIGH listings and live PyVEX
extraction. Upstream import is restricted to supported x86-64 operands,
types and transfers. Physical registers must fit the adapter ABI. Neither
tool translates arbitrary upstream dialects or verifies the machine lift.
Only replay trusted exported objects.

From the repository root with pinned Lean and Python 3.13:

```sh
python tools/ghidra-varint/vex-ghidra/replay_bridge.py --auto
```

This selects the automatic library and proof modules, builds their local
dependencies with Lake's strict settings, audits public theorem axioms,
freshly replays the closure and checks both Lean drivers. Lake's existing
Machine and Proofs.Machine globs cover these modules.

For both external suites install the hash-pinned PyVEX requirements,
pypcode 3.3.3, JPype1 1.6.0 and JDK 21. Set GHIDRA_HOME to the extracted
Ghidra 12.0 release verified against the digest in the AutoVP CLI guide.
Run the same command with `--auto --upstream` in that environment.

Optionally add `--angr-python /tmp/autopv-angr/bin/python` to
`--auto --upstream` after setting up the
[separate angr environment](../../../../../../tools/ghidra-varint/auto-pv/README.md#optional-independent-vex-execution).
This repeats the AutoPV suites with direct concrete execution of the emitted
IRSBs in angr. Relocation, abstract terminals and memory checks still use
the host ABI. The engine and hooks are outside the proof.
