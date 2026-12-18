# Physical handoff acceptance tests

The test passes emitted target operations and initial state to a separate
process. It withholds the original source program and expected result.
The second engine must reproduce the first engine's complete result,
including ordered memory events or the first diagnostic. These external
ABI adapters are tested and outside the Lean proofs.

* [PVP](pvp.md) starts with SLEIGH, then AutoPV and angr. Its handoff contains
  only printed IRSBs, labels, entry and program-free initial state.
  The intermediate body rows are withheld too.
* [VPV](vpv.md) starts with PyVEX, then AutoVP or AutoCalls and Ghidra. Its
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
lake env python3 tools/ghidra-varint/chain/test_chain.py --sweep --out /tmp/chain-results
```

The output directory must be new. Omit `--out` to discard artifacts.
Select a suite with `--case branch`, `--case complement`, `--case sqlite`,
`--case faults` or `--case calls`. Repeat the option to combine suites.

The branch suite checks six inputs against the fixed [native function](sample.S).
Add `--sweep` to replay both saved target programs in angr and Ghidra
over all 256 inputs, with initialized guard bytes and one process per
engine per direction. This adds no source lifts or Lean runs.
The native oracle checks RAX and changed bytes. Ordered events are
compared between engines. The other suites check NOT RAX, SQLite short
varint put/get at 127, 128 and 300, and nested calls with a successful
return and an expected mismatch. The mismatch must fail strict execution
and retain its diagnostic. The faults suite checks a missing successor and an uninitialized
load and verifies that zero fuel takes precedence over that fault.

Use `--pvp-only` for the SLEIGH direction alone. `--emit-only` runs
first-engine diagnostics without testing interoperability.

## Replay a handoff

The acceptance driver saves stripped inputs and translated listings.
After the example above, rerun either direction without Lean or source IR:

```sh
d=tools/ghidra-varint/chain
r=/tmp/chain-results/byte-255
"$VP" "$d/pvp.py" "$r/pvp-input.json" /tmp/ghidra.json --require-success
"$PV" "$d/vpv.py" "$r/vpv-input.json" /tmp/angr.json --require-success
```

The original emitters use different flag and register conventions. PVP
relocates AutoPV's R10–R14 flag carriers into persistent unique slots.
VPV consumes AutoVP's already relocated operations, fault tables and
Calls monitors. Neither path requires the other emitter's source schema.
Use strict mode to reject agreed faults and empty Calls execution.

## Additional checks

Install pypcode 3.3.3 in the Ghidra environment for the PVP regression.
Run from the repository root with the environment above:

```sh
lake env "$VP" tools/ghidra-varint/chain/pvp_test.py
lake env "$PV" tools/ghidra-varint/chain/vpv_test.py "$VP"
r=tools/ghidra-varint/vex-ghidra/replay_bridge.py
"$VP" "$r" --auto --upstream --angr-python "$PV"
"$VP" "$r"
```

The last two commands separately replay the automatic and legacy Lean
closures. The physical tests cover fixed trusted fixtures, including
changed target operations. They do not prove either external adapter.

AutoPV native validation uses short-lived POSIX fork workers to bound
LibVEX arena use. Run it in a single-threaded Linux process before
starting a JVM, or in a separate Python executable. The handoff driver
uses separate processes. VPV ends each conditional segment at the branch
so a taken edge cannot execute fallthrough memory hooks.
