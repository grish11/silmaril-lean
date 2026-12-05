#!/usr/bin/env python3
"""Check parsed flexible quantification, action composition, LiveHourClock and pinned cache theorems."""

import argparse
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
LIVENESS = "test-model/examples/SpecifyingSystems/Liveness/"
TLCE = "src/tla2sany/StandardModules/TLCExt.tla"
TLCE_SHA256 = "6c3e7e54cf1b8a4d2d1c7a5fd088f06452edce68ec28d8be99392cc0037a5399"
COMPOSITION = HERE / "composition"
# Pinned SANY levels for every definition of the composition fixture: `\cdot`
# has level 2 whatever its operands, ENABLED lowers it to 1 and `[]` raises it to 3.
COMPOSITION_LEVELS = {
    "Set": 2, "Copy": 2, "Chain": 2, "Unicode": 2, "Left": 2, "Right": 2, "Mismatch": 2,
    "Unframed": 2, "Constant": 2, "CanChain": 1, "Spec": 3,
}
# Each control is a semantic error of the pinned SANY and a level rejection in Lean.
EXCEEDS = "The level of argument 1 exceeds the maximum level allowed by the operator."
COMPOSITION_REJECTED = {
    "CompositionTemporal": EXCEEDS,
    "CompositionPrimed": EXCEEDS,
    "CompositionUnchanged": EXCEEDS,
    "CompositionBox": "[] followed by action not of form [A]_v.",
}
# SANY accepts INSTANCE replay of `\cdot`; the Lean level checker rejects it.
COMPOSITION_REPLAY = {"Replayed": 2}
# Pinned TLC has no default action composition. Its experimental
# `tlc2.tool.impl.Tool.cdot` path is incomplete under substitution and unused here.
TLC_COMPOSITION = "The current version of TLC does not support action composition."


def check_composition_sany(classes, work):
    """Compare the composition fixture and controls with the pinned semantic frontend."""
    oracles = [HERE / "SanyComposition.java", HERE.parent / "tla-parser" / "SanySyntax.java"]
    subprocess.run(["javac", "-cp", classes, "-d", str(work), *map(str, oracles)], check=True)
    java = ["java", "-cp", os.pathsep.join([str(work), classes])]

    def run(*args):
        subprocess.run([*java, *args], cwd=COMPOSITION, check=True)

    run("SanySyntax", "ActionComposition.tla", "accept")
    levels = [str(item) for pair in COMPOSITION_LEVELS.items() for item in pair]
    run("SanyComposition", "accept", "ActionComposition.tla", *levels)
    for module, message in COMPOSITION_REJECTED.items():
        run("SanyComposition", "reject", f"{module}.tla", message)
    replay = [str(item) for pair in COMPOSITION_REPLAY.items() for item in pair]
    run("SanyComposition", "accept", "CompositionHost.tla", *replay)
    print("Pinned SANY verdicts passed for the action composition fixture", flush=True)


def check_composition_tlc(classes, work):
    """Run the pinned TLC on a composed next-state relation."""
    lib = Path(classes).parent / "lib"
    path = os.pathsep.join([classes, *sorted(str(jar) for jar in lib.rglob("*.jar"))])
    result = subprocess.run(
        ["java", "-cp", path, "tlc2.TLC", "-workers", "1", "-metadir", str(work / "states"),
         "-config", "TlcComposition.cfg", "TlcComposition.tla"],
        cwd=COMPOSITION / "tlc", capture_output=True, text=True)
    if result.returncode == 0 or TLC_COMPOSITION not in result.stdout:
        raise RuntimeError(f"unexpected TLC verdict for TlcComposition:\n{result.stdout}{result.stderr}")
    print("Pinned TLC rejects action composition by default", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned SANY composition checks")
    parser.add_argument("--tlc", action="store_true", help="also run the pinned TLC composition probe")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    clock = runpy.run_path(str(HERE.parent / "tla-source-acceptance" / "check.py"))
    memory = runpy.run_path(str(HERE.parent / "tla-named-functions" / "check.py"))
    if any(source["REVISION"] != REVISION for source in (staging, clock, memory)):
        raise RuntimeError("review the temporal source acceptance pins")
    files = {
        path: staging["UPSTREAM"][path]
        for path in (LIVENESS + "LiveHourClock.tla", clock["HOUR_CLOCK"])
    }
    files.update({clock["NATURALS"]: clock["NATURALS_SHA256"], TLCE: TLCE_SHA256})
    subprocess.run(
        [
            lake, "build", "--wfail",
            "+Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs",
            "+Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Thms",
            "+Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Binders.Thms",
            "+Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Union.Thms",
            "+Silmaril.Logic.Temporal.TLA.Data.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Case.Thms",
            "+Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.RecordSet.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Collections.Tagged",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Tagged.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Predecessor.Defs",
            "+Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Thms",
            "+Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Thms",
            "+Silmaril.Logic.Temporal.TLA.StutterReduction.Thms",
            "+Mathlib.Data.Nat.Find",
        ],
        cwd=ROOT,
        check=True,
    )
    for fixture in ("Flexible", "ActionComposition"):
        subprocess.run(
            [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
             str(HERE / f"{fixture}.lean")],
            cwd=ROOT,
            check=True,
        )
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-temporal-") as temporary:
        for path, digest in files.items():
            staging["download"](
                f"{staging['RAW']}/{path}", Path(temporary) / Path(path).name, digest
            )
        subprocess.run(
            [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
             str(HERE / "LiveHourClock.lean")],
            cwd=ROOT,
            env={**os.environ, "SILMARIL_TLA_LIVE_CLOCK_FIXTURES": temporary},
            check=True,
        )
        memory["stage_write_through_cache_sources"](staging, Path(temporary))
        predicates = HERE.parent / "tla-named-functions"
        subprocess.run(
            [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
             f"--root={predicates}", "-o", str(Path(temporary) / "CachePredicates.olean"),
             str(predicates / "CachePredicates.lean")],
            cwd=ROOT,
            env={**os.environ, "SILMARIL_TLA_VMEM_FIXTURES": temporary},
            check=True,
        )
        lean_path = os.pathsep.join(filter(None, (temporary, os.environ.get("LEAN_PATH"))))
        for fixture in ("InstanceReplay", "WriteThroughCacheEnqueue", "WriteThroughCacheRefinement"):
            output = []
            if fixture == "InstanceReplay":
                output = [f"--root={HERE}", "-o", str(Path(temporary) / "InstanceReplay.olean")]
            subprocess.run(
                [lake, "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                 *output, str(HERE / f"{fixture}.lean")],
                cwd=ROOT,
                env={**os.environ, "LEAN_PATH": lean_path, "SILMARIL_TLA_MEMORY_FIXTURES": temporary},
                check=True,
            )
        if args.sany or args.tlc:
            classes = staging["build_sany"](Path(temporary))
            if args.sany:
                check_composition_sany(classes, Path(temporary))
            if args.tlc:
                check_composition_tlc(classes, Path(temporary))


if __name__ == "__main__":
    main()
