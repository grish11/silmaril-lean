#!/usr/bin/env python3
"""Check the Sequences `\\o`/`SubSeq` source denotations and optionally the pinned Java tools."""

import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURES = ROOT / "Silmaril/Logic/Temporal/TLA/DataElab/Sequences/Slices/Fixtures"
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
STANDARD = {
    "Naturals": "73f2a68412039aa86f37ad08f0d0fef50fa8327d0ad8806f515548c75e9d9d84",
    "Sequences": "f613cffe14133769f0972b6f6e0139aaf0773004a51bac88ada382426e3eb7f4",
}
# Definitions that hold in the reference interpretation and in TLC.
INVARIANTS = ("Joined", "EmptyLeft", "EmptyRight", "Grouped", "Middle", "Whole", "Single",
              "EmptyFirst", "EmptyLast", "Crossed", "Adjacent", "Spanning", "StateSplit")
# TLC raises an error where the reference body gives a value (EmptyNonSequence)
# or leaves it unspecified and the Lean source path applies a fixed policy.
ERRORS = {
    "EmptyNonSequence": "The first argument of SubSeq should be a sequence, but instead it is",
    "BelowDomain": "The second argument of SubSeq must be in the domain of its first argument",
    "AboveDomain": "The third argument of SubSeq must be in the domain of its first argument",
    "NonSequence": "Evaluating an expression of the form t \\o s when s is not a sequence",
}


# A module that extends Sequences cannot redeclare its operators, either at
# top level or in a LET. The Lean resolver reports the same conflicts.
SHADOWS = {
    "ShadowTop": "SubSeq(s, m, n) == s\n",
    "ShadowLet": "Probe == LET a \\o b == a IN <<1>> \\o <<2>>\n",
}


def tlc(jar, work, module, invariants):
    (work / f"{module}.cfg").write_text(
        "INIT Init\nNEXT Next\nINVARIANTS " + " ".join(invariants) + "\n", encoding="utf-8")
    return subprocess.run(
        ["java", "-cp", str(jar), "tlc2.TLC", "-workers", "1", module],
        cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60,
    )


def check_reference(staging, work):
    classes = staging["build_sany"](work)
    for name in (*STANDARD, "SlicesSource"):
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode != 0 or f"Semantic processing of module {name}" not in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    print("Pinned SANY accepted both standards and SlicesSource", flush=True)
    for name, body in SHADOWS.items():
        (work / f"{name}.tla").write_text(
            f"---- MODULE {name} ----\nEXTENDS Naturals, Sequences\n{body}====\n", encoding="utf-8")
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        if result.returncode == 0 or "already defined or declared" not in result.stdout:
            raise RuntimeError(f"SANY accepted {name}:\n{result.stdout}")
    print("Pinned SANY rejected the redeclarations " + ", ".join(SHADOWS), flush=True)
    upstream = Path(classes).parent
    # Ant's distribution includes an optional test class tree.
    (upstream / "test-class").mkdir(exist_ok=True)
    jar = work / "tla2tools.jar"
    subprocess.run(["ant", "-q", "-f", "customBuild.xml", f"-Ddist.file={jar}", "dist"],
                   cwd=upstream, check=True)
    result = tlc(jar, work, "SlicesSource", INVARIANTS)
    if result.returncode == 0 and "Model checking completed. No error has been found." in result.stdout:
        print("Pinned TLC checked " + ", ".join(INVARIANTS), flush=True)
    else:
        raise RuntimeError(f"Unexpected TLC result:\n{result.stdout}")
    for name, message in ERRORS.items():
        module = f"Slices{name}"
        (work / f"{module}.tla").write_text(
            f"---- MODULE {module} ----\nEXTENDS SlicesSource\n"
            f"Probe == {name} = {name}\n====\n", encoding="utf-8")
        result = tlc(jar, work, module, ("Probe",))
        if result.returncode == 0 or message not in result.stdout:
            raise RuntimeError(f"TLC accepted {name}:\n{result.stdout}")
        print(f"Pinned TLC rejected {name} ({message})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true", help="also run pinned SANY and TLC")
    parser.add_argument("--no-build", action="store_true", help="skip the Lake build of the test module")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the Sequences slice gate for the new reference revision")
    for name, digest in STANDARD.items():
        staging["verify"](FIXTURES / "standard" / f"{name}.tla", digest)
    if not args.no_build:
        subprocess.run(
            [lake, "build", "--wfail", "+Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Slices.Tests"],
            cwd=ROOT, check=True,
        )
    if args.reference:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-sequence-slices-") as directory:
            work = Path(directory)
            for name in STANDARD:
                shutil.copyfile(FIXTURES / "standard" / f"{name}.tla", work / f"{name}.tla")
            shutil.copyfile(FIXTURES / "SlicesSource.tla", work / "SlicesSource.tla")
            check_reference(staging, work)


if __name__ == "__main__":
    main()
