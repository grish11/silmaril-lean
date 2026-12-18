"""Seeded differential tests of bounded repository IR. No machine-code input."""
import argparse
from collections import Counter
import hashlib
import importlib
import json
import os
from pathlib import Path
import random
import signal
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DIRECTIONS = ("pvp", "vpv")
BATCH = 16
LIMIT = 4096


def rng(seed, direction, index):
    key = f"chain-v1:{seed}:{direction}:{index}".encode("ascii")
    return random.Random(int.from_bytes(hashlib.sha256(key).digest(), "big"))


def wire(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False)


def strip(direction, emitted, q):
    if direction == "pvp":
        return dict(entry=emitted["entry"], labels=emitted["labels"], irsbs=emitted["irsbs"],
                    request={k: q[k] for k in ("regs", "memory", "layout", "pc", "fuel")})
    keys = ("layout", "guest", "state", "fuel", "mode", "pc", "expected")
    return dict(program=emitted["program"],
                context={k: emitted["context"][k] for k in keys if k in emitted["context"]})


def fault_kinds(error):
    # Only descend through the two documented fault wrappers.
    if isinstance(error, str):
        return {error}
    kind, = error
    field = {"vex": "fault", "mem": "f"}.get(kind)
    return {kind} | (fault_kinds(error[kind][field]) if field else set())


def check(direction, fault, first, second):
    if wire(first) != wire(second):
        raise ValueError("complete results differ")
    if fault is None:
        keys = {"regs", "memory"} if direction == "pvp" else {"ok"}
        if set(first) != keys:
            raise ValueError("expected successful execution")
    elif set(first) != {"error"} or fault not in fault_kinds(first["error"]):
        raise ValueError(f"expected fault {fault}")


def produce(direction, requests):
    folder = HERE.parent / ("auto-pv" if direction == "pvp" else "auto-vp")
    sys.path.insert(0, str(folder))
    if direction == "vpv":
        from run import translate
        for q in requests:
            yield translate(q)
        return

    from run import compare
    # One Lean process for the entire batch. Preserve completed lines on failure.
    lean = subprocess.run(
        ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--run", folder / "Export.lean"],
        input="".join(wire(q) + "\n" for q in requests), text=True, stdout=subprocess.PIPE)
    for q, line in zip(requests, lean.stdout.splitlines(), strict=True):
        yield compare(q, json.loads(line), angr_check=True)
    lean.check_returncode()


def worker(direction, stage):
    if direction not in DIRECTIONS or stage not in ("first", "second"):
        raise ValueError("invalid worker")
    inputs = json.load(sys.stdin)
    if stage == "first":
        for q, out in zip(inputs, produce(direction, inputs), strict=True):
            print(wire(dict(artifact=strip(direction, out, q), first=out["result"])), flush=True)
    else:
        adapter = importlib.import_module(direction)
        for art in inputs:
            if direction == "pvp":
                out = adapter.saved(art, art["request"])
            else:
                out = adapter.chain(art)
                if "ok" in out["result"] and not out["trace"]:
                    raise ValueError("empty VPV execution")
            print(wire(dict(second=out["result"])), flush=True)


def batch(direction, stage, inputs, timeout):
    pv = (direction == "pvp") == (stage == "first")
    py = os.environ["PV" if pv else "VP"]
    # Fresh executables keep LibVEX fork workers and the JVM separate.
    with tempfile.TemporaryFile() as err:
        proc = subprocess.Popen([py, "-B", __file__, "_worker", direction, stage],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                stderr=err, start_new_session=True)
        try:
            output, _ = proc.communicate(wire(inputs).encode(), timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            output, _ = proc.communicate()
            reason = f"timeout after {timeout}s"
        else:
            reason = f"exit {proc.returncode}" if proc.returncode else ""
        for line in output.splitlines():
            yield json.loads(line)
        if reason:
            err.seek(max(0, err.tell() - 2048))
            raise RuntimeError(reason + ": " + err.read().decode(errors="replace"))


def campaign(args, direction, generate):
    indices = range(args.count) if args.index is None else [args.index]
    counts = Counter()
    for offset in range(0, len(indices), BATCH):
        records = []
        stage = "generate"
        try:
            for i in indices[offset:offset+BATCH]:
                rec = dict(seed=args.seed, direction=direction, index=i)
                family, q, fault = generate(rng(args.seed, direction, i), i)
                rec.update(family=family, request=q, fault=fault)
                if not q["program" if direction == "pvp" else "blocks"] or q.get("expected") == []:
                    raise ValueError("empty input")
                records.append(rec)
            for stage, key in (("first", "request"), ("second", "artifact")):
                replies = batch(direction, stage, [r[key] for r in records], args.timeout)
                for rec in records:
                    reply = next(replies, None)
                    if reply is None:
                        raise ValueError("missing worker output")
                    rec.update(reply)
                    if stage == "second":
                        check(direction, rec["fault"], rec["first"], rec["second"])
                        counts[rec["family"], rec["fault"] or "success"] += 1
                if next(replies, None) is not None:
                    raise ValueError("extra worker output")
        except Exception as exc:
            replay = (f"lake env python3 tools/ghidra-varint/chain/test_random.py "
                      f"--seed {args.seed} --direction {direction} --index {rec['index']} "
                      f"--timeout {args.timeout}")
            rec.update(stage=stage, error=f"{type(exc).__name__}: {exc}"[:2200], replay=replay)
            if args.index is None:
                rec["batch_replay"] = replay.replace(f"--index {rec['index']}", f"--count {args.count}")
            args.failures.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile("w", dir=args.failures, suffix=".json",
                                             prefix=f"{direction}-{rec['index']}-", delete=False) as f:
                json.dump(rec, f, indent=2)
            raise SystemExit(f"{rec['error']}\nSaved {f.name}\n{replay}") from exc
    if not counts:
        raise ValueError("no cases ran")
    print(direction, "seed", args.seed, "passed", sum(counts.values()), sorted(counts.items()), flush=True)


def options(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seed", type=int, default=13295)
    p.add_argument("--direction", choices=(*DIRECTIONS, "both"), default="both")
    group = p.add_mutually_exclusive_group()
    group.add_argument("--count", type=int, default=16, help="cases per direction")
    group.add_argument("--index", type=int, help="replay one zero-based index")
    p.add_argument("--timeout", type=int, default=120, help="seconds per worker batch")
    p.add_argument("--failures", type=Path, default=Path(tempfile.gettempdir()) / "chain-failures")
    args = p.parse_args(argv)
    if not 1 <= args.count <= LIMIT or not 1 <= args.timeout <= 600:
        p.error(f"count must be 1..{LIMIT} and timeout 1..600")
    if args.index is not None and (not 0 <= args.index < LIMIT or args.direction == "both"):
        p.error(f"index must be 0..{LIMIT-1} and requires one direction")
    return args


if __name__ == "__main__":
    if sys.argv[1:2] == ["_worker"]:
        worker(*sys.argv[2:])
    else:
        args = options()
        for direction in DIRECTIONS if args.direction == "both" else (args.direction,):
            campaign(args, direction, importlib.import_module("random_" + direction).generate)
