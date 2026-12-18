"""One engine process per sweep. Accept only trusted test_chain.py artifacts."""
import argparse
import json
from pathlib import Path
import sys


def pvp_runner(side, folder):
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "auto-pv"))
    from pvp_listing import read_block

    art = json.loads((folder / "pvp-input.json").read_text())
    code = {int(k): read_block(int(k), s) for k, s in art["irsbs"].items()}
    labels = {int(k): v for k, v in art["labels"].items()}
    entry = art["entry"]
    if side == "angr":
        import angr_engine
        from run import access
    else:
        import pvp

    def execute(memory):
        context = dict(art["request"], memory=memory)
        if side == "angr":
            return angr_engine.execute(code, labels, entry, context, access)
        return pvp.chain(code, labels, entry, context)["result"]

    return execute


def vpv_runner(side, folder):
    art = json.loads((folder / "vpv-input.json").read_text())
    if side == "angr":
        import vpv
        program = vpv.Program(art["program"], False)
    else:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "auto-vp"))
        import engine

    def execute(memory):
        context = dict(art["context"], state=memory)
        if side == "angr":
            return vpv.execute(program, context, [])
        return engine.execute(art["program"], context)

    return execute


def sweep(direction, side, folder):
    run = (pvp_runner if direction == "pvp" else vpv_runner)(side, folder)
    rows = []
    for x in range(256):
        memory = dict(base=0, bytes=[9]*80, events=[])
        memory["bytes"][16] = x
        rows.append(run(memory))
    (folder / f"{direction}-{side}-sweep.json").write_text(json.dumps(rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("direction", choices=("pvp", "vpv"))
    parser.add_argument("side", choices=("angr", "ghidra"))
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    sweep(args.direction, args.side, args.folder)
