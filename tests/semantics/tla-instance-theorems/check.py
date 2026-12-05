#!/usr/bin/env python3
"""Compare imported instance theorems with pinned SANY and TLAPS.

The Lean verdicts are the `#guard`s and kernel equations in
`Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Examples`, which
this script builds. `--sany` checks that the pinned SANY frontend accepts the
same library and host modules, with constant level for the replayed members.
`--tlapm` runs the pinned TLAPS on host theorems that cite the imported fact
and compares each theorem's verdict. The citation hosts mirror the parsed host
proofs of `Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Examples`,
which this script also builds.
"""

import argparse
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tarfile
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REVISION = "bc1b506bdcad80bb518bf3776a9161c34ff0fc4c"
TLAPM_URL = ("https://github.com/tlaplus/tlapm/releases/download/1.6.0-pre/"
             "tlapm-1.6.0-pre-x86_64-linux-gnu.tar.gz")
TLAPM_SHA256 = "48bf961665547bb6789b73a494a5b1d692003c59cce3a8a8ee0e5171c59e1314"

LIBRARIES = {
    "ImportLib": "CONSTANT c\nASSUME NonZero == c # 0\nTHEOREM T == c # 0 BY NonZero",
    "ImportMid": "CONSTANT e\nK == INSTANCE ImportLib WITH c <- e",
    # An opaque operator, so a backend cannot prove the goal without the import.
    "ImportOp": "CONSTANT c, P(_)\nASSUME Holds == P(c)\nTHEOREM Lifted == P(c) /\\ P(c) BY Holds",
    # A goal that is not its premise, proved by HAVE.
    "ImportImp": "CONSTANT c, k\nASSUME NonZero == c # 0\nTHEOREM Imp == k = 1 => c # 0\n"
                 "<1> HAVE k = 1\n<1> QED BY ONLY NonZero",
}

# Each host: module body, SANY levels of selected definitions, and TLAPS
# verdicts by theorem name (True: every obligation proved).
HOSTS = [
    ("Host",
     "CONSTANT d, e\nI == INSTANCE ImportLib WITH c <- d\n"
     "Premise == d # 0\nGoal == d # 0\nWrongPremise == d # 1\nOther == e # 0\n"
     "ReplayedPremise == I!NonZero\nReplayedGoal == I!T",
     "Premise=0,Goal=0,ReplayedPremise=0,ReplayedGoal=0", {}),
    ("TheoremHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\n"
     "THEOREM Conditional == ASSUME d # 0 PROVE d # 0 BY I!T\n"
     "THEOREM Implication == d # 0 => d # 0 BY I!T\n"
     "THEOREM Unconditional == d # 0 BY I!T\n"
     "THEOREM UnconditionalOnly == d # 0 BY ONLY I!T\n"
     "THEOREM NoCitation == d # 0 OBVIOUS",
     "",
     {"Conditional": True, "Implication": True, "Unconditional": False,
      "UnconditionalOnly": False, "NoCitation": False}),
    # Citing the instantiated assumption adds an obligation for it, which fails.
    # It has its own module: tlapm treats that obligation as trivial when an
    # earlier theorem of the module, even a failed one, states the same formula.
    ("AssumptionHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\n"
     "THEOREM ViaAssumption == d # 0 BY I!NonZero",
     "", {"ViaAssumption": False}),
    ("OperatorHost",
     "CONSTANT d, Q(_)\nL == INSTANCE ImportOp WITH c <- d, P <- Q\n"
     "THEOREM WithPremise == ASSUME Q(d) PROVE Q(d) /\\ Q(d) BY L!Lifted\n"
     "THEOREM NoPremise == Q(d) /\\ Q(d) BY L!Lifted\n"
     "THEOREM NoPremiseOnly == Q(d) /\\ Q(d) BY ONLY L!Lifted\n"
     "THEOREM ChangedReplacement == ASSUME NEW z, Q(d) PROVE Q(z) /\\ Q(z) BY L!Lifted",
     "",
     {"WithPremise": True, "NoPremise": False, "NoPremiseOnly": False,
      "ChangedReplacement": False}),
    ("NestedHost",
     "CONSTANT d\nH == INSTANCE ImportMid WITH e <- d\nPremise == d # 0\nGoal == d # 0\n"
     "Replayed == H!K!T\n"
     "THEOREM NestedConditional == ASSUME d # 0 PROVE d # 0 BY H!K!T\n"
     "THEOREM NestedUnconditional == d # 0 BY H!K!T",
     "Replayed=0",
     {"NestedConditional": True, "NestedUnconditional": False}),
    # Host proofs of the InstanceCitations regressions. A theorem expected to fail
    # has its own module, for the reason given at AssumptionHost.
    ("CitationHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\nASSUME HostFact == d # 0\n"
     "THEOREM Good == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!T, Good!H\n"
     "THEOREM Cited == d # 0 BY ONLY I!T, HostFact",
     "", {"Good": True, "Cited": True}),
    # TLA+2 §7.4.1: the hypothesis of a named theorem is not usable, and ONLY
    # drops usable facts. tlapm uses it without ONLY (Conditional above).
    ("RequestedHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\n"
     "THEOREM Requested == ASSUME d # 0 PROVE d # 0 BY ONLY I!T",
     "", {"Requested": False}),
    ("UncitedHypothesisHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\n"
     "THEOREM Uncited == ASSUME H :: d # 0 PROVE d # 0 BY ONLY I!T",
     "", {"Uncited": False}),
    ("ScopedHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\nASSUME HostFact == d # 0\nUSE HostFact\n"
     "THEOREM Scoped == d # 0 BY ONLY I!T",
     "", {"Scoped": False}),
    ("UsedHost",
     "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d\nASSUME HostFact == d # 0\nUSE HostFact\n"
     "THEOREM Used == d # 0 BY I!T",
     "", {"Used": True}),
    ("LiftedHost",
     "CONSTANT d, j\nI == INSTANCE ImportImp WITH c <- d, k <- j\n"
     "THEOREM Lifted == ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp, Lifted!H",
     "", {"Lifted": True}),
    ("LiftedCitationOnlyHost",
     "CONSTANT d, j\nI == INSTANCE ImportImp WITH c <- d, k <- j\n"
     "THEOREM CitationOnly == ASSUME H :: d # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp",
     "", {"CitationOnly": False}),
    ("LiftedWrongPremiseHost",
     "CONSTANT d, j\nI == INSTANCE ImportImp WITH c <- d, k <- j\n"
     "THEOREM WrongPremise == ASSUME H :: j # 0 PROVE j = 1 => d # 0 BY ONLY I!Imp, WrongPremise!H",
     "", {"WrongPremise": False}),
    ("NestedCitationHost",
     "CONSTANT d\nH == INSTANCE ImportMid WITH e <- d\n"
     "THEOREM Nested == ASSUME A :: d # 0 PROVE d # 0 BY ONLY H!K!T, Nested!A",
     "", {"Nested": True}),
    # Instantiation alone yields no obligation.
    ("InstanceOnly", "CONSTANT d\nI == INSTANCE ImportLib WITH c <- d", "", {}),
]


def stage(directory):
    for name, body in {**LIBRARIES, **{name: body for name, body, _, _ in HOSTS}}.items():
        (directory / f"{name}.tla").write_text(f"---- MODULE {name} ----\n{body}\n====\n",
                                               encoding="utf-8")


def check_sany(staging, work):
    classes = staging["build_sany"](work)
    for name in [*LIBRARIES, *(name for name, _, _, _ in HOSTS)]:
        result = subprocess.run(
            ["java", "-cp", classes, "tla2sany.SANY", "-error-codes", f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=30,
        )
        accepted = result.returncode == 0 and f"Semantic processing of module {name}" in result.stdout
        if not accepted or "Warnings" in result.stdout:
            raise RuntimeError(f"Unexpected SANY result for {name}:\n{result.stdout}")
    levels = HERE.parent / "tla-named-functions" / "SanyLevels.java"
    subprocess.run(["javac", "-cp", classes, "-d", str(work), str(levels)], check=True)
    for name, _, verdict, _ in HOSTS:
        if not verdict:
            continue
        checks = [part for entry in verdict.split(",") for part in entry.split("=")]
        subprocess.run(["java", "-cp", os.pathsep.join([str(work), classes]), "SanyLevels",
                        f"{name}.tla", *checks], cwd=work, check=True, timeout=30)
    print(f"Pinned SANY accepted {len(LIBRARIES) + len(HOSTS)} modules with the expected levels",
          flush=True)


def install_tlapm(staging, work):
    archive = work / "tlapm.tar.gz"
    staging["download"](TLAPM_URL, archive, TLAPM_SHA256)
    with tarfile.open(archive) as source:
        source.extractall(work / "tlapm-install", filter="data")
    return next((work / "tlapm-install").glob("**/bin/tlapm"))


def obligation_verdicts(output):
    """Map each obligation to its source line and to whether some prover closed it."""
    lines, closed = {}, {}
    for block in output.split("@!!BEGIN")[1:]:
        fields = dict(re.findall(r"^@!!(\w+):(.*)$", block, re.MULTILINE))
        if fields.get("type") != "obligation":
            continue
        identifier = fields["id"]
        lines[identifier] = int(fields["loc"].split(":")[0])
        status = fields.get("status", "")
        closed[identifier] = closed.get(identifier, False) or status in ("proved", "trivial")
    return lines, closed


def check_tlapm(staging, work, tlapm):
    if tlapm is None:
        tlapm = install_tlapm(staging, work)
    for name, body, _, expected in HOSTS:
        result = subprocess.run(
            [str(tlapm), "--cleanfp", "--nofp", "--toolbox", "0", "0", "-I", str(work),
             f"{name}.tla"],
            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600,
        )
        lines, closed = obligation_verdicts(result.stdout)
        if not expected:
            if lines:
                raise RuntimeError(f"TLAPS generated obligations for {name}:\n{result.stdout}")
            continue
        source_lines = f"---- MODULE {name} ----\n{body}\n====\n".splitlines()
        for theorem, proved in expected.items():
            line = next(index + 1 for index, text in enumerate(source_lines)
                        if text.startswith(f"THEOREM {theorem} =="))
            obligations = [identifier for identifier, at in lines.items() if at == line]
            actual = bool(obligations) and all(closed[identifier] for identifier in obligations)
            if actual != proved:
                raise RuntimeError(f"Unexpected TLAPS verdict for {name}!{theorem}:\n{result.stdout}")
    print(f"Pinned TLAPS verdicts passed for {sum(len(h[3]) for h in HOSTS)} theorems", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sany", action="store_true", help="also run the pinned SANY frontend")
    parser.add_argument("--tlapm", action="store_true", help="also run the pinned TLAPS")
    parser.add_argument("--tlapm-binary", type=Path,
                        help="an installed tlapm from the pinned archive, instead of downloading it")
    args = parser.parse_args()
    lake = os.environ.get("LAKE", "lake")
    staging = runpy.run_path(str(HERE.parent / "tla-parser" / "check.py"))
    if staging["REVISION"] != REVISION:
        raise RuntimeError("review the instance theorem cases after the SANY revision changes")
    subprocess.run(
        [lake, "build", "--wfail",
         "+Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceTheorems.Examples",
         "+Silmaril.Logic.Temporal.TLA.ProofFrontEnd.InstanceCitations.Examples"],
        cwd=ROOT, check=True,
    )
    with tempfile.TemporaryDirectory(prefix="silmaril-tla-instance-theorems-") as temporary:
        work = Path(temporary)
        stage(work)
        if args.sany:
            check_sany(staging, work)
        if args.tlapm or args.tlapm_binary:
            check_tlapm(staging, work, args.tlapm_binary)
            shutil.rmtree(work / "tlapm-install", ignore_errors=True)


if __name__ == "__main__":
    main()
