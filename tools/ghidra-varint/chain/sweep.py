"""One engine process per sweep. Accept only trusted test_chain.py artifacts."""
import argparse
import json
from pathlib import Path
import sys


def sweep(side, folder):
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

    rows = []
    for x in range(256):
        memory = dict(base=0, bytes=[9]*80, events=[])
        memory["bytes"][16] = x
        context = dict(art["request"], memory=memory)
        if side == "angr":
            result = angr_engine.execute(code, labels, entry, context, access)
        else:
            result = pvp.chain(code, labels, entry, context)["result"]
        rows.append(result)
    (folder / (side + "-sweep.json")).write_text(json.dumps(rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("side", choices=("angr", "ghidra"))
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    sweep(args.side, args.folder)
