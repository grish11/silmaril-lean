"""Recheck the SSA-v2 command ledger from local Git objects. No notes blobs are read."""

import argparse
from pathlib import Path
import re

from stage_edition import git, history, prior, require, table
from generate import blocks, DECL

# These are source spellings. Replacement theorems may have different hypotheses.
RETIRED = {
    "7dd768b2": {"FonPrivApart", "fonStop_of", "fonGiveOk_of"},
    "46a688ce": {"sfw_gate_keep_false", "fwd_lazy_inf", "fwdHyp_stageF"},
    "f556fa20": {"OLTr1", "OLCh", "S4Adv", "StTr"},
}


def commands(repo, pin, path):
    """Read the column-zero command layout of these modules, including nested scopes."""
    namespace = []
    for _, text in blocks("\n".join(git(repo, "show", pin + ":" + path))):
        word = "section" if text.startswith("noncomputable section") else text.split()[0]
        if word in {"namespace", "section"}:
            namespace.append(text.split()[1] if word == "namespace" else "")
        elif word == "end":
            namespace.pop()
        elif path == "lean/SSA/SC/Std/UnitPred.lean" and text == 'local macro "ok" : term => `(by decide)':
            continue
        elif decl := DECL.match(text):
            kind, name = decl.groups()
            if kind.startswith("private "):
                continue
            full = ".".join(p for p in [*namespace, name] if p)
            if name.startswith("_root_."):
                full = name.removeprefix("_root_.")
            require(re.fullmatch(r"[\w.']+", full), "Unexpected command at " + path)
            yield full, kind
        elif word not in {"import", "open", "universe", "set_option", "variable", "include"}:
            raise ValueError("Unrecognized command in " + path)
    require(not namespace, "Unclosed scope in " + path)


def ledger(repo):
    history(repo)
    pins = [p for p, _, _ in prior.rows(table("pins"))]
    index = prior.rows(table("names"))[1:]
    check_commands(repo, pins, index, RETIRED)


def check_commands(repo, pins, index, removals, withdrawn=()):
    def path_of(stem):
        base = "lean/SSA/" if stem.startswith("RA.") else "lean/SSA/SC/"
        return base + stem.replace(".", "/") + ".lean"

    paths = ["lean/SSA/SC/"]
    if any(stem.startswith("RA.") for stem, *_ in index):
        paths.append("lean/SSA/RA/")

    base, end = pins[0], pins[-1]
    modules = {path_of(stem) for stem, *_ in index}
    changes = [git(repo, "diff", "--name-only", a, b, "--", *paths)
               for a, b in zip(pins, pins[1:])]
    scope = modules.union(*changes)
    present = set(git(repo, "ls-tree", "-r", "--name-only", base, "--", *paths))
    records = {p: dict(commands(repo, base, p)) for p in scope & present}
    initial = set().union(*records.values())
    previous, retired = initial, {}
    for pin, changed in zip(pins[1:], changes, strict=True):
        for p in changed:
            if pin == end and withdrawn and p == "lean/SSA/RA/SoundUnifFalse.lean":
                require(not git(repo, "ls-tree", pin, "--", p), "Expected removed module")
                del records[p]
            else:
                records[p] = dict(commands(repo, pin, p))
        now = set().union(*records.values())
        require(len(now) == sum(map(len, records.values())), "Repeated source command")
        if removed := previous - now:
            retired[pin[:8]] = {n.removeprefix("SSA.SC.Pool.") for n in removed}
        previous = now
    require(retired == removals, "Different intermediate removals")
    require(initial - previous == {r[1] for r in withdrawn}, "Unexpected earlier removals")
    for stem, name, _, _ in withdrawn:
        require(dict(commands(repo, pins[-2], path_of(stem))).get(name) == "theorem",
                "Wrong retiring module of " + name)
    added = {k for _, k, _, _, owner in index if owner == "-"}
    require(previous - initial == added, "Incomplete command additions")
    for stem, name, _, kind, _ in index:
        path = path_of(stem)
        require(records[path].get(name) == kind, "Unexpected command " + name)
    print(f"{len(added)} additions, {len(index) - len(added)} new owners of earlier commands "
          f"and {sum(map(len, retired.values()))} retired names at {end[:8]}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="local Git store containing the relevant SC blobs")
    ledger(parser.parse_args().repo)
