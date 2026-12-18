"""Check the 7f394f5c cumulative import or compare either full original project."""

import argparse
import csv
from pathlib import Path
from tempfile import TemporaryDirectory

import rank_delta
import stage_history
import stage_edition as stage
from stage_edition import HERE, core, operators, prior, require, split

PIN = "7f394f5c8c21de5007736dc2c4e6437b224cf017"
ROOT = "Silmaril.SSA.Krishnaswami7f394f5c.Thms"
HASHES = {
    "retired": "af6a99471a34d0ab58cb56bc3c58f4722fe0824cd832467e31c6f3e9c4ab3de5",
    "pins": "b4e0cd6b12d56e39e2898c35949015798f93d77548911fb6685ff081194293d8",
    "inputs": "0feb06c86541dd9ab4b3c2d5493be08bf76e6737768746f40c5b4e7b63c87766",
    "names": "0593e18c5c1c9645b7dcd663065acce5c7f90eaa7ec9e07416fcc849a96f7bd9",
    "generated": "8003724499b651a9aba8ed470219bc957e3674ced7b70c9ac660922d9ebc69b6",
    "inventories": "f1eb2dc25e6f0ac39be7df29668c3298fb8cf4d974ee7cc30138e9f984a03e0c",
}
GENERATED_DAG = "c922c5f673c07812de3af32265aebb08d9ce57f7c79bf30f977805b4f16d6b51"
GENERATED_REPORT = "41bd74d9dbc5e499fb3fa5096eb7f5debb6ca95537855815224626726b3c5eb5"


def table(name):
    path = HERE / ("rank-" + name + ".tsv")
    require(prior.digest(path.read_bytes()) == HASHES[name], "Changed " + path.name)
    return path


def history(repo):
    stage.history(None)
    pins = prior.rows(table("pins"))
    require(pins[0] == prior.rows(stage.table("pins"))[-1] and pins[-1][0] == PIN
            and len(pins) == 64 and len({r[1] for r in pins}) == 29, "Wrong history")
    delta = prior.rows(table("inputs"))[1:]
    require(len(delta) == 152 and sum(r[1] == "-" for r in delta) == 57, "Wrong input delta")
    withdrawn = prior.rows(table("retired"))[1:]
    require(len(withdrawn) == 8, "Wrong number of retired earlier theorems")
    deleted = {"lean/SSA/RA/SoundUnifFalse.lean"}
    require({p for p, _, h in delta if h == "-"} == deleted, "Wrong deleted inputs")
    if repo is not None:
        stage.check_delta(repo, pins, delta, deleted)
        removals = {PIN[:8]: {r[1] for r in withdrawn}, "4672f138": {"MFBegsOk"},
                    "8b299573": {"I3BeginOk'", "i3BeginOk'", "S4CarryOk", "S4CarryKOk"}}
        stage_history.check_commands(repo, [p for p, _, _ in pins],
                                     prior.rows(table("names"))[1:], removals, withdrawn)


def prepare(tmp):
    _, maps, older = stage.prepare(tmp)
    families = stage.imports(ROOT)
    require(families[0] == stage.ROOT, "Missing predecessor")
    orders = [[ROOT], [*reversed(families), ROOT]]
    before = dict(prior.rows(tmp / stage.PIN[:8]))
    commands = prior.rows(table("names"))[1:]
    changes = {}
    for _, src, dst, _, prev in commands:
        require(src not in changes and dst == src.replace("SSA.", "SSA.V7f394f5c.", 1),
                "Unexpected new name " + src)
        if prev != "-":
            require(prior.lookup(src, [before]) == prev, "Changed earlier owner of " + src)
        changes[src] = dst
    require(len(changes) == 967 and sum(r[-1] == "-" for r in commands) == 592, "Wrong delta")
    layers = [before, changes]
    for _, src, retained, now in prior.rows(table("retired"))[1:]:
        require(src not in changes and prior.lookup(src, layers) == retained
                and now in changes.values(), "Wrong retained owner or counterpart for " + src)
    children = prior.rows(table("generated"))[1:]
    require(len(children) == 205 and all(prior.lookup(n, layers) == v for n, v in children),
            "Changed generated identities")
    operators.write_map(tmp / PIN[:8], layers)
    with table("inventories").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    require(len(rows) == 2 and rows[0] == older[-1] and rows[1]["pin"] == PIN[:8],
            "Wrong compiler inventories")
    return orders, maps, rows


def generated(tmp, directory, orders):
    """Include even unranged constructors, eliminators, projections and recursor rules."""
    commands = prior.rows(table("names"))[1:]
    parents = tuple(src + "." for _, src, _, k, _ in commands if k in ("structure", "inductive"))
    names = [n for n, _ in prior.rows(table("generated"))[1:]]
    # Exclude named source commands and internal matcher/auxiliary names.
    graph = {r[0] for r in prior.rows(tmp / (PIN[:8] + ".deps"))}
    children = {n for n in graph if n.startswith(parents) and "._" not in n and ".match_" not in n}
    require(len(parents) == 15 and sorted(children - {r[1] for r in commands}) == names,
            "Different generated family")
    selection, data = tmp / "children", tmp / "children.jsonl"
    selection.write_text("".join(n + "\n" for n in names))
    with data.open("wb") as stream:
        prior.run("lake", "env", tmp / "export", "export-names", selection, cwd=directory, output=stream)
    require(prior.digest(data.read_bytes()) == GENERATED_DAG, "Different generated DAG")
    for roots in orders:
        result = prior.run("lake", "env", tmp / "verify", "paired", "5", "205", "205",
                           data, tmp / PIN[:8], *roots)
        require(prior.digest(result) == GENERATED_REPORT, "Different generated comparison")
    print("Matched 205 generated identities in both orders.")


def run_clients(tmp, orders):
    """Exercise the five results independently and with both cumulative orders."""
    companion = "Silmaril.SSA.RunSoundness.Thms"
    head = "module\npublic import " + companion + "\n"
    client = (HERE / "RunClient.lean").read_text()
    require(client.startswith(head), "Unexpected standalone companion import")

    def audit(name, text):
        file = tmp.joinpath(*name.split(".")).with_suffix(".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)
        core.lean(tmp, "-o", file.with_suffix(".olean"), file)
        print(core.lean(tmp, "--run", HERE / "Closure.lean", "stage-client", name,
                        root=HERE).decode(), end="")

    audit("tests.ssa.cumulative.RunClient", client)
    for i, roots in enumerate([[split.CURRENT, companion], [companion, *orders[1]]]):
        imports = "".join(("public " if m == companion else "") + "import " + m + "\n" for m in roots)
        audit("RunClient" + str(i), "module\n" + imports + client.removeprefix(head))
    audit("SegmentClient", (HERE / "SegmentClient.lean").read_text())
    # The segment client imports the standalone run client and reuses its closed derivation.
    prior.run("lake", "env", "env", f"LEAN_PATH={tmp}:{core.search_path()}",
              "leanchecker", "--fresh", "SegmentClient")
    print("Fresh closed fixUnif clients passed for runs (both flags) and segments (true).")


def public(tmp, orders, maps):
    split.compare.executable(tmp, "verify", ".")
    prior.run("lake", "env", "python3", "-B", HERE / "regression.py", tmp / "verify")
    print("Comparator mutation controls passed.")
    split.compile_audit(tmp, ".")
    for pin in (stage.PIN, PIN):
        print(prior.run("lake", "env", tmp / "closure", "joint-" + pin[:8]).decode(), end="")
    for roots in orders:
        for driver, args in [("StageOwners", []), ("StageOwners", ["rank"]), ("MergeOwners", ["rank"])]:
            print(core.lean(tmp, "--run", HERE / (driver + ".lean"), *args, *roots,
                            root=HERE).decode(), end="")
        operators.constructors(tmp, ".", roots)
        split.compare.compare(tmp, roots)
    stage.client_guide(tmp, orders, "Stage", stage.PIN)
    stage.client_guide(tmp, orders, "Rank", PIN)
    split.clients(tmp, maps, orders)
    run_clients(tmp, orders)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local Git store with both revisions")
    parser.add_argument("--previous", type=Path, help="original Lean project at 76b54c82")
    parser.add_argument("--endpoint", type=Path, help="original Lean project at 7f394f5c")
    args = parser.parse_args()
    if bool(args.source) != bool(args.previous or args.endpoint):
        parser.error("use --source with --previous and/or --endpoint")
    history(args.source)
    with TemporaryDirectory() as name:
        tmp = Path(name)
        orders, maps, rows = prepare(tmp)
        if not args.source:
            public(tmp, orders, maps)
            return
        split.compare.executable(tmp, "verify", ".")
        for pin, directory, row in zip([stage.PIN, PIN], [args.previous, args.endpoint], rows, strict=True):
            if directory is None:
                continue
            directory = directory.resolve()
            require(not (directory / "lakefile.lean").exists(), "Expected only the pinned TOML project")
            split.check_inputs(args.source, directory, pin, int(row["modules"]))
            split.compile_audit(tmp, directory)
            split.compare.executable(tmp, "export", directory)
            split.compare_pin(tmp, directory, row, orders)
            if pin == PIN:
                generated(tmp, directory, orders)
        if args.previous and args.endpoint:
            rank_delta.check(tmp / (stage.PIN[:8] + ".jsonl"), tmp / (PIN[:8] + ".jsonl"),
                             prior.rows(table("names"))[1:], prior.rows(table("generated"))[1:],
                             {r[1] for r in prior.rows(table("retired"))[1:]})
        for pin, directory in [(stage.PIN, args.previous), (PIN, args.endpoint)]:
            if directory is None:
                continue
            prior.run("lake", "env", "leanchecker", "--fresh", "SSA", cwd=directory)
            print(pin[:8], "fresh source replay passed")


if __name__ == "__main__":
    main()
