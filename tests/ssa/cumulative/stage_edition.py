"""Check Krishnaswami's stage edition in Silmaril and optionally at either source pin."""

import argparse
import csv
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import split_edition as split
from history import HERE, git
from split_edition import core, inventory, operators, prior, require

BASE = "f590ad4c25f3d06f230ba6003979ce238038d957"
PIN = "76b54c824fea5b0eb3c6009760bf49f7014a9c18"
ROOT = "Silmaril.SSA.Krishnaswami76b54c82.Thms"
INDEPENDENT = ["Silmaril.SSA." + topic + ".Thms"
               for topic in ("StageBatch", "StageDemand.Heap", "StageForward", "StageLink")]
HASHES = {
    "pins": "981e3921017028b5aff4e2b594590a487496ab964849a6e5b4a80e1edbfe4fb0",
    "inputs": "a00e573ac79442d9175f6b1eda38ca92ceef3fa95d1cd8e1c193f3daecc50af4",
    "names": "8546b231d6781a517a36aa58520abe53a46e2f9d0a1574b5227609d3187f9bed",
    "inventories": "66c3118367ea79df3b4e67d1f6d7fe698a831544b557abcaf0a95064559b5c7b",
}


def table(name):
    file = HERE / ("stage-" + name + ".tsv")
    require(prior.digest(file.read_bytes()) == HASHES[name], "Changed " + file.name)
    return file


def history(repo):
    pins = prior.rows(table("pins"))
    require(pins[0][0] == BASE and pins[-1][0] == PIN and len(pins) == 57, "Wrong history")
    require(len({r[1] for r in pins}) == 32, "Wrong Lean tree count")
    require(pins[:2] == prior.rows(HERE / "split-pins.tsv")[-2:], "Previous pin changed")
    delta = prior.rows(table("inputs"))[1:]
    if repo is None:
        return
    check_delta(repo, pins, delta)


def check_delta(repo, pins, delta, deleted=frozenset()):
    base, pin = pins[0][0], pins[-1][0]
    parents = git(repo, "rev-list", "--reverse", "--parents", base + ".." + pin)
    require(parents == [b[0] + " " + a[0] for a, b in zip(pins, pins[1:])],
            "Different parent chain")
    for p, lean, notes in pins:
        require(git(repo, "rev-parse", p + ":lean", p + ":notes") == [lean, notes],
                "Different source trees at " + p)
    paths = ["lean/SSA.lean", "lean/SSA", "lean/lakefile.toml",
             "lean/lake-manifest.json", "lean/lean-toolchain"]

    def blobs(commit):
        rows = git(repo, "ls-tree", "-r", commit, "--", *paths)
        return {p: info.split()[2] for info, p in (r.split("\t") for r in rows)}

    before, after = blobs(base), blobs(pin)
    require(before.keys() - after.keys() == deleted, "Unexpected deletion")
    changes = [(p, before.get(p, "-"), after.get(p, "-"))
               for p in sorted(before.keys() | after.keys()) if before.get(p) != after.get(p)]
    require(changes == list(map(tuple, delta)), "Different build input delta")


def imports(mod):
    return re.findall(r"^public import (\S+)$", inventory.path(mod).read_text(), re.M)


def prepare(tmp):
    split.check_current()
    families = imports(ROOT)
    require(families[0] == split.PINNED, "Missing predecessor")
    orders = [[ROOT], [*reversed(families), ROOT]]
    _, maps, _, _ = split.prepare(tmp)
    layers = maps[1]
    changes = {}
    for _, source, target, _, previous in prior.rows(table("names"))[1:]:
        require(source not in changes and target == source.replace("SSA.", "SSA.V76b54c82.", 1),
                "Invalid new name " + source)
        if previous != "-":
            require(prior.lookup(source, layers) == previous, "Changed earlier name " + source)
        changes[source] = target
    operators.write_map(tmp / PIN[:8], [*layers, changes])
    with table("inventories").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    require([r["pin"] for r in rows] == [BASE[:8], PIN[:8]], "Wrong comparison pins")
    require(rows[0] == split.inventories()[BASE[:8]], "Changed predecessor inventory")
    return orders, maps, rows


def public(tmp, orders, maps):
    split.compile_audit(tmp, ".")
    for pin in [BASE, PIN]:
        print(prior.run("lake", "env", tmp / "closure", "joint-" + pin[:8]).decode(), end="")
    for order in orders:
        for driver, args in [("StageOwners", []), ("MergeOwners", ["stage"])]:
            print(core.lean(tmp, "--run", HERE / (driver + ".lean"), *args, *order,
                            root=HERE).decode(), end="")
        operators.constructors(tmp, ".", order)
        split.compare.compare(tmp, order)
    split.clients(tmp, maps, orders)
    client_guide(tmp, orders, "Stage", PIN)


def client_guide(tmp, orders, label, pin):
    client = (HERE / (label + "Client.lean")).read_text()
    reverse = [*reversed(INDEPENDENT), *orders[1]]
    for i, roots in enumerate([[split.CURRENT, *INDEPENDENT], reverse]):
        name = label + "Client" + str(i)
        body = re.sub(r"^import \S+\n", "", client, flags=re.M)
        imports = "".join("import " + m + "\n" for m in roots)
        file = tmp / (name + ".lean")
        file.write_text("module\n" + imports + body.removeprefix("module\n"))
        core.lean(tmp, "-o", file.with_suffix(".olean"), file)
        print(core.lean(tmp, "--run", HERE / "Closure.lean", "stage-client", name,
                        root=HERE).decode(), end="")
    guide = prior.DOC / ("krishnaswami-" + pin[:8] + ".md")
    blocks = re.findall(r"^```lean\n(.*?)^```$", guide.read_text(), re.M | re.S)
    require(len(blocks) == 1, "Missing guide example in " + guide.name)
    (tmp / (label + "Guide.lean")).write_text(blocks[0])
    core.lean(tmp, tmp / (label + "Guide.lean"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local Git store containing both revisions")
    parser.add_argument("--previous", type=Path, help="original Lean project at f590ad4c")
    parser.add_argument("--endpoint", type=Path, help="original Lean project at 76b54c82")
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
        for pin, directory, row in zip([BASE, PIN], [args.previous, args.endpoint], rows, strict=True):
            if directory is None:
                continue
            directory = directory.resolve()
            split.check_inputs(args.source, directory, pin, int(row["modules"]))
            split.compile_audit(tmp, directory)
            split.compare.executable(tmp, "export", directory)
            split.compare_pin(tmp, directory, row, orders)
            prior.run("lake", "env", "leanchecker", "--fresh", "SSA", cwd=directory)
            print(pin[:8], "fresh source replay passed")


if __name__ == "__main__":
    main()
