# Physical handoff acceptance tests

The test passes emitted target operations and initial state to a separate
process. It withholds the original source program and expected result.
The second engine must reproduce the first engine's complete result,
including ordered memory events or the first diagnostic. These external
ABI adapters are tested and outside the Lean proofs.

* [PVP](pvp.md) starts with SLEIGH, then AutoPV and angr. Its handoff contains
  only printed IRSBs, labels, entry and program-free initial state.
  The intermediate body rows are withheld too.
* VPV starts with PyVEX, then AutoVP or AutoCalls and Ghidra. Its
  handoff contains the relocated p-code program and execution context.

Use trusted local emitter output only. The formats include relocation,
terminal and memory conventions. Arbitrary Ghidra or LibVEX programs
are outside this contract.

## Run

From the repository root on Linux AMD64 with GCC, the pinned Lean
toolchain, and the separate [angr](../auto-pv/README.md#optional-independent-vex-execution)
and [Ghidra](../auto-vp/README.md) Python environments:

```sh
export PV=/tmp/autopv-angr/bin/python
export VP=/path/to/ghidra-env/bin/python
export GHIDRA_HOME=/path/to/ghidra_12.0_PUBLIC
h=Silmaril.Machine.Ghidra.Varint.VexGhidra
lake build --wfail +$h.AutoPV.Defs +$h.AutoVPIO.Defs
lake env python3 tools/ghidra-varint/chain/test_chain.py --pvp-only --out /tmp/chain-results
```

The output directory must be new. Omit `--out` to discard artifacts.
Select a suite with `--case branch`, `--case complement`, `--case sqlite`,
`--case faults` or `--case calls`. Repeat the option to combine suites.

The branch suite checks six inputs against the fixed [native function](sample.S).
Add `--sweep` to replay the saved PVP listings in angr and Ghidra
over all 256 inputs, with initialized guard bytes and one process per
engine. This adds no source lifts or Lean runs.
The native oracle checks RAX and changed bytes. Ordered events are
compared between engines. The other suites check NOT RAX, SQLite short
varint put/get at 127, 128 and 300, and nested calls with a successful
return and an expected mismatch. The mismatch must fail strict execution
and retain its diagnostic. The faults suite checks an uninitialized
load and verifies that zero fuel takes precedence over that fault.

At this checkpoint use `--pvp-only` for the implemented handoff,
including NOT RAX. VPV and base VEX complement support are pending.
`--emit-only` diagnoses first engines without testing interoperability.
