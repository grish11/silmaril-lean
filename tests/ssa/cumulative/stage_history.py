"""Recheck the SSA-v2 command ledger from local Git objects. No notes blobs are read."""

import argparse
from pathlib import Path
import re

from stage_edition import BASE, PIN, git, history, prior, require, table
from generate import blocks, DECL

# These are source spellings. Replacement theorems may have different hypotheses.
RETIRED = {
    "7dd768b2": {"FonPrivApart", "fonStop_of", "fonGiveOk_of"},
    "46a688ce": {"sfw_gate_keep_false", "fwd_lazy_inf", "fwdHyp_stageF"},
    "f556fa20": {"OLTr1", "OLCh", "S4Adv", "StTr"},
}


def commands(repo, pin, path):
    """Read the column-zero command layout of these SC modules, including nested scopes."""
    namespace = []
    for _, text in blocks("\n".join(git(repo, "show", pin + ":" + path))):
        word = text.split()[0]
        if word in {"namespace", "section"}:
            namespace.append(text.split()[1] if word == "namespace" else "")
        elif word == "end":
            namespace.pop()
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
    modules = {"lean/SSA/SC/" + stem.replace(".", "/") + ".lean" for stem, *_ in index}
    changes = [git(repo, "diff", "--name-only", a, b, "--", "lean/SSA/SC/")
               for a, b in zip(pins, pins[1:])]
    scope = modules.union(*changes)
    present = set(git(repo, "ls-tree", "-r", "--name-only", BASE, "--", "lean/SSA/SC/"))
    records = {p: dict(commands(repo, BASE, p)) for p in scope & present}
    initial = set().union(*records.values())
    previous, retired = initial, {}
    for pin, paths in zip(pins[1:], changes, strict=True):
        for p in paths:
            records[p] = dict(commands(repo, pin, p))
        now = set().union(*records.values())
        require(len(now) == sum(map(len, records.values())), "Repeated SC command")
        if removed := previous - now:
            retired[pin[:8]] = {n.removeprefix("SSA.SC.Pool.") for n in removed}
        previous = now
    require(retired == RETIRED, "Different intermediate removals")
    require(initial <= previous, "Earlier command missing at endpoint")
    added = {k for _, k, _, _, owner in index if owner == "-"}
    require(previous - initial == added, "Incomplete command additions")
    for stem, name, _, kind, _ in index:
        path = "lean/SSA/SC/" + stem.replace(".", "/") + ".lean"
        require(records[path].get(name) == kind, "Unexpected command " + name)
    print(f"{len(added)} additions, {len(index) - len(added)} new owners of earlier commands "
          f"and {sum(map(len, retired.values()))} retired intermediate names at {PIN[:8]}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="local Git store containing the relevant SC blobs")
    ledger(parser.parse_args().repo)
