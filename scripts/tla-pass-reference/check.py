#!/usr/bin/env python3
"""Check the pass-to-reference certificate fixtures against Lean and pinned SANY."""

import argparse
import os
from pathlib import Path
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"

LET_PRIME = "VARIABLES x, u\nNext == {}\n"

# The source texts of `Silmaril/Logic/Temporal/TLA/PassReference/Examples.lean`, and the
# level SANY must give `Next`. The Lean fixture certifies the first three, lowers the
# next two without a certificate and rejects the last as state level.
CASES = [
    ("LetPrime", LET_PRIME.format("(LET y == x IN y = u)' /\\ x # u"), "2"),
    ("CurrentReading", LET_PRIME.format("(LET y == x IN y' = u) /\\ x # u"), "2"),
    ("PassReference", "CONSTANT c\nVARIABLES x, u\n"
     "Next == LET y == x IN (y' = u /\\ ~(x = c)) \\/ (u' # u => FALSE)\n", "2"),
    ("Membership", LET_PRIME.format("x \\in {u} /\\ x' = u"), "2"),
    ("Call", "VARIABLES x, u\nInc == x' = u\nNext == Inc /\\ x # u\n", "2"),
    ("Unprimed", LET_PRIME.format("(LET y == x IN y = u) /\\ x # u"), "1"),
]


def stage(directory):
    for name, units, _ in CASES:
        (directory / f"{name}.tla").write_text(f"---- MODULE {name} ----\n{units}====\n",
                                               encoding="utf-8")


def check_sany(staging, work):
    classes = staging["build_sany"](work)
    subprocess.run(["javac", "-cp", classes, "-d", str(work),
                    str(ROOT / "tests/semantics/tla-named-functions/SanyLevels.java")], check=True)
    for name, _, level in CASES:
        subprocess.run(["java", "-cp", os.pathsep.join([str(work), classes]), "SanyLevels",
                        f"{name}.tla", "Next", level], cwd=work, check=True, timeout=30)
    print(f"Pinned SANY verdicts and levels passed for {len(CASES)} modules", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned SANY semantic oracle")
    parser.add_argument("--no-build", action="store_true", help="skip the Lean build of the fixture")
    args = parser.parse_args()
    staging = runpy.run_path(str(ROOT / "tests/semantics/tla-parser/check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the pass-reference fixture after the parser fixture revision changes")
    if not args.no_build:
        lake = os.environ.get("LAKE", "lake")
        subprocess.run([lake, "build", "--wfail", "Silmaril.Logic.Temporal.TLA.PassReference.Examples"],
                       cwd=ROOT, check=True)
    if args.sany:
        with tempfile.TemporaryDirectory(prefix="silmaril-tla-pass-reference-") as temporary:
            work = Path(temporary)
            stage(work)
            check_sany(staging, work)


if __name__ == "__main__":
    main()
