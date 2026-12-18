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

## Seeded differential tests

Use the same PV, VP, GHIDRA_HOME and Lean setup above. These tests
generate bounded repository IR only. They do not lift random machine
bytes or execute native sample functions. Both stages use the existing
physical adapters. Lean checks the first translation. The second stage
receives only emitted IR and initial state. Complete results must match,
including ordered events, continuation stacks and fault payloads. Each
generator specifies success or an expected fault kind in advance.

```sh
d=tools/ghidra-varint/chain
python3 "$d/random_selftest.py"
lake env python3 "$d/test_random.py"
lake env python3 "$d/test_random.py" --seed 20261218 --count 128
lake env python3 "$d/test_random.py" --seed 20261218 --direction vpv --index 14
```

The default seed is 13295 with 16 cases per direction. Count is bounded
at 4096. Each zero-based index uses its own SHA-256-derived random stream
keyed by seed and direction. Reproduce with the same checkout and Python
version. Each worker handles up to 16 cases with a 120-second timeout.
Use `--timeout` to adjust it. Failures exit nonzero and save a JSON file
under the system temporary directory's `chain-failures` folder or
`--failures DIR`. It includes the replay command, request, stripped
artifact and results as available. For worker failures the first missing
reply identifies the candidate case. Use the batch replay command if
the failure depends on preceding cases.

The automatic upstream replay with `--auto --upstream --angr-python "$PV"`
runs the default live smoke in both directions using its fresh Lean build.
Run it with `"$VP"` and GHIDRA_HOME configured. Omitting the separate
angr interpreter skips the live smoke.

The existing CI helpers job discovers `scripts/test_ghidra_random.py`.
It runs the standard-library self-tests with Python site packages disabled,
including a deliberate event-order mismatch. It does not install or start
Ghidra or angr.

Each group of 16 consecutive indices covers all families once.
[PVP](random_pvp.py) exercises arithmetic, aliases, flag carriers,
memory regions, branches and loops. [VPV](random_vpv.py) includes
complement, lazy conditions, overlapping accesses, early exits, word
loads and direct or indirect calls. Each group expects 13 successes
and three faults per direction. For the VPV first-fault family the
intent is a memory fault. The engines must agree on its exact payload.

## Live CI

The separate [Live Ghidra and angr workflow](../../../.github/workflows/ghidra-angr.yml)
runs both real engines on hosted Ubuntu for PRs touching the listed model,
adapter, toolchain or workflow paths. GitHub can truncate large path diffs.
Check that the job actually ran. Every run tests seed 23, indices 0–15 in
both directions, including VPV regressions 8 and 10. Nightly (04:37 UTC)
and manual runs add 128 cases per direction with seed 1000000 plus the
workflow run number. Reruns retain that seed. Scheduled runs use the default
branch and may be delayed.

Replay from the tested checkout on Linux with JDK 21, Python 3.12 and elan
using the repository toolchain. Set JAVA_HOME to the JDK. Run as a regular
user on x86-64 with a fresh installation directory. Setup verifies the Ghidra
archive and Python package hashes. Only mulpyplexer builds from source,
using the pinned build tools.

```bash
cd tools/ghidra-varint
root="$(mktemp -d)/ir-engines"
bash chain/setup-ci.sh "$root"
export PV="$root/pv/bin/python" VP="$root/vp/bin/python"
export GHIDRA_HOME="$root/ghidra_12.0_PUBLIC"
export TMPDIR="$root"
lake build --wfail +Silmaril.Machine.Ghidra.Varint.VexGhidra.{AutoPV,AutoVPIO}.Defs
lake env python3.12 chain/test_random.py --seed 23 --count 16
lake env python3.12 chain/test_random.py --seed 23 --direction vpv --index 8
```

Use the logged seed and count for a full replay or the failing direction and
index for one case. On comparison failure, available synthetic JSON records
are retained for three days. Setup failures may produce no record. These
bounded tests exercise supported IR and intentional source faults. They
provide no proof of the external engines or adapters.
