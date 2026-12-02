#!/usr/bin/env python3
"""Head-to-head kernel benchmark: `Chunk1024.compress1024` vs #6961's `Swar.chunkOutputNat … 1024`.

Both backends check the same equation (same chunk value, counter, root flag and expected output
from the independent Python reference in `../blake3-kernel/bench.py`) in the same `lean` process.
Cases are interleaved: each repetition alternates the backend order, so drift in the machine
affects both. The kernel-only harness is `../blake3-kernel/Harness.lean` (`decide` mode).

Cases: test pattern and seeded random bytes; chaining value with counter 5 and with a counter
above 2^32; singleton ROOT (counter 0, a real one-chunk hash).

    lake build Silmaril.Crypto.Blake3.Chunk1024.Defs
    python3 -I benchmarks/blake3-chunk-perf/bench1024.py [--runs 10] [--reps 4]

Prints one TSV row per (repetition, case, backend), then pooled medians and the ratio.
"""

import argparse
import importlib.util
import os
import random
import statistics
import subprocess
import sys
import tempfile

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
KDIR = os.path.join(REPO, "benchmarks", "blake3-kernel")
_spec = importlib.util.spec_from_file_location("blake3_kernel_bench", os.path.join(KDIR, "bench.py"))
ref = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ref)

BACKENDS = {
    "lib Swar.chunkOutputNat": lambda root, ctr, v: f"Swar.chunkOutputNat {root} {ctr} 1024 {v}",
    "Chunk1024.compress1024": lambda root, ctr, v: f"Chunk1024.compress1024 {root} {ctr} {v}",
}


def cases():
    pat, rnd = ref.pattern(1024, 0), random.Random(9).randbytes(1024)
    for kind, data in (("pattern", pat), ("random", rnd)):
        for label, root, ctr in (("CV ctr=5", False, 5), ("CV ctr=2^32+0x23456789", False, 0x123456789),
                                 ("ROOT ctr=0", True, 0)):
            yield f"{kind} {label}", root, ctr, data


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--runs", type=int, default=10, help="kernel checks per case and repetition")
    p.add_argument("--reps", type=int, default=4, help="interleaved repetitions (order alternates)")
    args = p.parse_args()
    harness = open(os.path.join(KDIR, "Harness.lean")).read().replace("import Lean\n", "")
    src = ("import Lean\nimport Silmaril.Crypto.Blake3.Swar.Defs\nimport Silmaril.Crypto.Blake3.Chunk1024.Defs\n"
           + harness + "\nopen Silmaril Silmaril.Crypto.Blake3\nset_option maxHeartbeats 0\n")
    names = list(BACKENDS)
    for rep in range(args.reps):
        for label, root, ctr, data in cases():
            v = int.from_bytes(data, "little")
            exp = ref.pack(ref.chunk_output(ctr, data, root))
            rs = "true" if root else "false"
            for name in (names if rep % 2 == 0 else names[::-1]):
                src += f'#kbench "{rep}\\t{label}\\t{name}" decide {args.runs} : {BACKENDS[name](rs, ctr, v)} = {exp}\n'
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "Bench1024.lean")
        open(path, "w").write(src)
        res = subprocess.run(["lake", "env", "lean", path], cwd=REPO, capture_output=True, text=True)
    print(ref.environment())
    print("rep\tcase\tbackend\tmode\tmedian_ms\tmin_ms\theartbeats_k\truns_ms")
    rows = []
    lines = res.stdout.splitlines()
    for i, line in enumerate(lines):
        if "KBENCH\t" in line:
            row = line.split("KBENCH\t", 1)[1]
            j = i
            while "]" not in row and j + 1 < len(lines):  # the run list may wrap
                j += 1
                row += " " + lines[j].strip()
            print(row)
            rows.append(row.split("\t"))
    if res.returncode != 0 or any("error" in l for l in res.stdout.splitlines()):
        print(res.stdout[-3000:] + res.stderr[-2000:], file=sys.stderr)
        sys.exit(1)
    # Pooled: all individual runs of a (case, backend) across repetitions.
    print("\n# pooled over repetitions: case\tbackend\tmedian_ms\tmin_ms\tmax_ms\theartbeats_k")
    pooled = {}
    for rep, case, backend, _mode, _med, _mn, hb, runs in rows:
        vals = [float(x) for x in runs.strip("[]").split(",")]
        pooled.setdefault((case, backend), ([], hb))[0].extend(vals)
    for (case, backend), (vals, hb) in pooled.items():
        print(f"# {case}\t{backend}\t{statistics.median(vals):.2f}\t{min(vals):.2f}\t{max(vals):.2f}\t{hb}")
    print("\n# speedup (pooled median lib / pooled median compress1024), and per-repetition range")
    for label, *_ in cases():
        lib, new = pooled[(label, names[0])][0], pooled[(label, names[1])][0]
        per = []
        for rep in range(args.reps):
            m = {r[2]: float(r[4]) for r in rows if r[0] == str(rep) and r[1] == label}
            per.append(m[names[0]] / m[names[1]])
        print(f"# {label}\t{statistics.median(lib) / statistics.median(new):.2f}x\t"
              f"[{min(per):.2f}x, {max(per):.2f}x]")


if __name__ == "__main__":
    main()
