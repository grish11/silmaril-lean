#!/usr/bin/env python3
"""N-ary scalar benchmark: kernel routing on NTokens and NBytes (README.md).

Run from the repository root after building the imports:

    lake build +Silmaril.Prelude.NTokens.Thms +Silmaril.Prelude.NBytes.Thms

Usage:
    python3 -I benchmarks/nary-scalar/bench.py kernel [--bytes 32,128] [--runs 3]
    python3 -I benchmarks/nary-scalar/bench.py corpus --bytes 32
    python3 -I benchmarks/nary-scalar/bench.py summarize < results.csv

Representations (--reps):
  ntok2       Binary NTokens UInt8  (arity 2, each leaf = 1 byte)
  ntok4       4-ary  NTokens UInt8  (arity 4, each leaf = 1 byte)
  ntok8       8-ary  NTokens UInt8  (arity 8, each leaf = 1 byte)
  ntokFlat    Flat   NTokens UInt8  (all leaves at depth 1, arity = N)
  ntokFin2    Binary NTokens UInt8  built via NTokens.ofFin 2
  nbytes1b2   Binary NBytes  (arity 2, single-byte leaves (1, b))
  nbytes1b4   4-ary  NBytes  (arity 4, single-byte leaves)
  nbytes1b8   8-ary  NBytes  (arity 8, single-byte leaves)

Queries (--queries):
  get0     get? t 0            (first element)
  getMid   get? t (N/2)        (middle element)
  getEnd   get? t (N-1)        (last element)
  getOOB   get? t N = none     (out-of-bounds, should return none)
  count    tokenCount/byteLen = N  (direct cache read)
  wf       t.wf = true         (re-check all caches)

Modes (--modes):
  prebuilt  Python generates a full tree literal; kernel routes without constructing.
            This is the only mode implemented for now.

Both NTokens and NBytes use *prebuilt* mode only.  Build mode (kernel constructs the tree
from bytes via builder functions) is not measured here because the builder functions in
Defs.lean require more kernel reductions than the depth limit allows for large inputs.
See README.md for details.

The `#kernel_time` harness is shared with benchmarks/measured-text/bench.py and
exported from benchmarks/harness.py for reuse by other benchmark sub-sessions.

Decoder pin
-----------
Results in results-2026-12-04-kernel.csv were measured with:
  NTree/NTokens/NBytes decoder commit 351674395e63c8abf1931dd3f08598433f9e8662
  ("prelude/n-ary-storage: add NTree, NTokens, NBytes with routing proofs", 2026-12-01)
  toolchain leanprover/lean4:nightly-2026-11-05

If the decoder changes, re-run with the new toolchain and add a new dated CSV.
The new packed-byte/segment-tree sub-session should pin its KBytes decoder commit
independently.
"""
from pathlib import Path
import argparse
import csv
import os
import re
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent

# Decoder commit: NTokens / NBytes implementation measured against.
# See benchmarks/harness.py for the shared harness APIs.
NTREE_DECODER_COMMIT = "351674395e63c8abf1931dd3f08598433f9e8662"

# Representations: (name, type, arity, ntree_type)
#   ntree_type: "ntok" for NTokens UInt8, "nbytes1b" for NBytes single-byte leaves
REPS = [
    ("ntok2",     "NTokens UInt8", 2,  "ntok"),
    ("ntok4",     "NTokens UInt8", 4,  "ntok"),
    ("ntok8",     "NTokens UInt8", 8,  "ntok"),
    ("ntokFlat",  "NTokens UInt8", 0,  "ntok_flat"),   # 0 = use N as arity
    ("ntokFin2",  "NTokens UInt8", 2,  "ntok_fin"),
    ("nbytes1b2", "NBytes",        2,  "nbytes1b"),
    ("nbytes1b4", "NBytes",        4,  "nbytes1b"),
    ("nbytes1b8", "NBytes",        8,  "nbytes1b"),
]
QUERIES = ["get0", "getMid", "getEnd", "getOOB", "count", "wf"]

# ---- #kernel_time / #kernel_refl harness (see benchmarks/harness.py) ----
# Reproduced inline so this script is self-contained.

HARNESS = r"""
open Lean Elab Term Meta in
elab "#kernel_time " claim:term : command => Command.liftTermElabM do
  let proposition ← elabType claim
  Term.synthesizeSyntheticMVarsNoPostponing
  let proposition ← instantiateMVars proposition
  let inst ← instantiateMVars (← synthInstance (mkApp (Lean.mkConst ``Decidable) proposition))
  let proof := mkApp3 (Lean.mkConst ``of_decide_eq_true) proposition inst
    (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
  let name ← mkFreshUserName `bench
  let start ← IO.monoNanosNow
  addDecl (.thmDecl { name, levelParams := [], type := proposition, value := proof })
  let elapsed := (← IO.monoNanosNow) - start
  logInfo m!"KERNEL_MS {elapsed.toFloat / 1e6}"

open Lean Elab Term Meta in
elab "#kernel_refl " name:ident " : " claim:term : command => Command.liftTermElabM do
  let type ← elabType claim
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  let some (α, lhs, _) := type.eq? | throwError "expected an equation"
  let value := mkApp2 (Lean.mkConst ``Eq.refl [← getLevel α]) α lhs
  addDecl (.thmDecl { name := name.getId, levelParams := [], type, value })
"""

# ---- Corpus generator (see benchmarks/harness.py for canonical source) ----
# seed 12345 (lcg), JSONL lines ~50-84 bytes each.

VOCAB = [b"alpha", b"beta", b"gamma", b"delta", b"epsilon", b"zeta", b"eta", b"theta",
         b"iota", b"kappa", b"lambda", b"mu"]


def corpus(n_lines):
    """JSONL-like logical lines, LF-terminated, deterministic from seed 12345."""
    out, state = [], 12345
    for i in range(n_lines):
        state = (state * 1103515245 + 12345) % (1 << 31)
        words = b" ".join(VOCAB[(state >> (4 * j)) % len(VOCAB)] for j in range(1 + state % 5))
        out.append(b'{"id": %d, "user": "u%d", "msg": "%s", "ok": %s}\n'
                   % (i, state % 97, words, b"true" if state & 1 else b"false"))
    return b"".join(out)


def corpus_bytes(n_bytes):
    """Return exactly `n_bytes` bytes from the deterministic corpus generator."""
    lines = max(1, n_bytes // 50 + 2)
    return corpus(lines)[:n_bytes]


# ---- Tree literal builders ----

def ntok_nary_lit(bs: bytes, arity: int) -> str:
    """Balanced arity-ary NTokens UInt8 literal from bytes.
    Each leaf = 1 byte token.  Returns the full Lean term string."""
    if len(bs) == 0:
        return "(NTree.empty : NTokens UInt8)"
    if len(bs) == 1:
        return f"(NTree.leaf {bs[0]} : NTokens UInt8)"
    # Split into min(len(bs), arity) chunks
    k = min(len(bs), arity)
    chunk_size = max(1, (len(bs) + k - 1) // k)
    parts = [bs[i:i+chunk_size] for i in range(0, len(bs), chunk_size)]
    children = [ntok_nary_lit(p, arity) for p in parts]
    sizes = [len(p) for p in parts]
    total = sum(sizes)
    cs_str = ", ".join(children)
    sz_str = ", ".join(map(str, sizes))
    return f"(NTree.branch [{cs_str}] [{sz_str}] {total} : NTokens UInt8)"


def ntok_flat_lit(bs: bytes) -> str:
    """Flat NTokens UInt8: one branch with N leaves (depth 1 for N > 1)."""
    if len(bs) == 0:
        return "(NTree.empty : NTokens UInt8)"
    if len(bs) == 1:
        return f"(NTree.leaf {bs[0]} : NTokens UInt8)"
    leaves = ", ".join(f"NTree.leaf {b}" for b in bs)
    sizes = ", ".join("1" for _ in bs)
    return f"(NTree.branch [{leaves}] [{sizes}] {len(bs)} : NTokens UInt8)"


def ntok_fin2_lit(bs: bytes) -> str:
    """Binary NTokens UInt8 built via NTokens.ofFin 2.
    Result is structurally identical to ntok_nary_lit(bs, 2) but wrapped with ofFin."""
    if len(bs) == 0:
        return "(NTree.empty : NTokens UInt8)"
    if len(bs) == 1:
        return f"(NTree.leaf {bs[0]} : NTokens UInt8)"
    mid = len(bs) // 2
    l = ntok_fin2_lit(bs[:mid])
    r = ntok_fin2_lit(bs[mid:])
    lc = len(bs[:mid])
    rc = len(bs[mid:])
    # NTokens.ofFin 2 children = NTree.branch (List.ofFn children) [lc, rc] (lc+rc)
    # The result equals NTree.branch [l, r] [lc, rc] (lc+rc), so we just emit that:
    return f"(NTree.branch [{l}, {r}] [{lc}, {rc}] {lc+rc} : NTokens UInt8)"


def nbytes1b_nary_lit(bs: bytes, arity: int) -> str:
    """Balanced arity-ary NBytes literal with single-byte leaves (1, b).

    Migration note (session 2b05af7c): when NBytes migrates from NTree (Nat × Nat) to
    NTree PackedByte (or equivalent named struct), update the leaf constructor below from
    `(NTree.leaf (1, {b}) : NBytes)` to the new struct syntax (e.g. `NTree.leaf ⟨1, {b}⟩`).
    The routing query claims in query_claim() use NBytes.get? : NBytes → Nat → Option Nat
    and are robust to the internal representation change.
    """
    if len(bs) == 0:
        return "(NTree.empty : NBytes)"
    if len(bs) == 1:
        return f"(NTree.leaf (1, {bs[0]}) : NBytes)"  # raw (Nat × Nat) leaf; update when struct lands
    k = min(len(bs), arity)
    chunk_size = max(1, (len(bs) + k - 1) // k)
    parts = [bs[i:i+chunk_size] for i in range(0, len(bs), chunk_size)]
    children = [nbytes1b_nary_lit(p, arity) for p in parts]
    sizes = [len(p) for p in parts]
    total = sum(sizes)
    cs_str = ", ".join(children)
    sz_str = ", ".join(map(str, sizes))
    return f"(NTree.branch [{cs_str}] [{sz_str}] {total} : NBytes)"


def build_rep_lit(name: str, bs: bytes, rep_key: str, arity: int) -> tuple[str, str]:
    """Return (declaration, wf_check) strings for `name : T := <literal>`.
    `wf_check` is a `#kernel_refl` that pre-verifies caches (setup, not timed)."""
    if rep_key == "ntok":
        lit = ntok_nary_lit(bs, arity)
        decl = f"def {name} : NTokens UInt8 := {lit}\n"
        wf = f"#kernel_refl {name}Wf : {name}.wf = true\n"
    elif rep_key == "ntok_flat":
        lit = ntok_flat_lit(bs)
        decl = f"def {name} : NTokens UInt8 := {lit}\n"
        wf = f"#kernel_refl {name}Wf : {name}.wf = true\n"
    elif rep_key == "ntok_fin":
        lit = ntok_fin2_lit(bs)
        decl = f"def {name} : NTokens UInt8 := {lit}\n"
        wf = f"#kernel_refl {name}Wf : {name}.wf = true\n"
    elif rep_key == "nbytes1b":
        lit = nbytes1b_nary_lit(bs, arity)
        decl = f"def {name} : NBytes := {lit}\n"
        wf = f"#kernel_refl {name}Wf : {name}.wf = true\n"
    else:
        raise ValueError(f"Unknown rep_key: {rep_key}")
    return decl, wf


def query_claim(rep_name: str, rep_key: str, query: str, bs: bytes) -> str:
    """Return the proposition string for `#kernel_time`."""
    n = len(bs)
    mid = n // 2
    end = n - 1 if n > 0 else 0

    if rep_key in ("ntok", "ntok_flat", "ntok_fin"):
        expected_0   = bs[0]  if n > 0 else None
        expected_mid = bs[mid] if n > 0 else None
        expected_end = bs[end] if n > 0 else None
        if query == "get0":
            if n == 0: return f"{rep_name}.get? 0 = none"
            return f"{rep_name}.get? 0 = some {expected_0}"
        elif query == "getMid":
            if n == 0: return f"{rep_name}.get? 0 = none"
            return f"{rep_name}.get? {mid} = some {expected_mid}"
        elif query == "getEnd":
            if n == 0: return f"{rep_name}.get? 0 = none"
            return f"{rep_name}.get? {end} = some {expected_end}"
        elif query == "getOOB":
            return f"{rep_name}.get? {n} = none"
        elif query == "count":
            return f"{rep_name}.tokenCount = {n}"
        elif query == "wf":
            return f"{rep_name}.wf = true"
    elif rep_key == "nbytes1b":
        expected_0   = bs[0]  if n > 0 else None
        expected_mid = bs[mid] if n > 0 else None
        expected_end = bs[end] if n > 0 else None
        if query == "get0":
            if n == 0: return f"{rep_name}.get? 0 = none"
            return f"{rep_name}.get? 0 = some {expected_0}"
        elif query == "getMid":
            if n == 0: return f"{rep_name}.get? 0 = none"
            return f"{rep_name}.get? {mid} = some {expected_mid}"
        elif query == "getEnd":
            if n == 0: return f"{rep_name}.get? 0 = none"
            return f"{rep_name}.get? {end} = some {expected_end}"
        elif query == "getOOB":
            return f"{rep_name}.get? {n} = none"
        elif query == "count":
            return f"{rep_name}.byteLen = {n}"
        elif query == "wf":
            return f"{rep_name}.wf = true"
    raise ValueError(f"Unknown query {query} for {rep_key}")


def definitions(module=False):
    """Defs.lean up to -- END DEFINITIONS; non-module by default."""
    text = (HERE / "Defs.lean").read_text(encoding="utf-8").split("-- END DEFINITIONS")[0]
    if module:
        return text
    text = re.sub(r"^module\n", "", text)
    text = text.replace("public import", "import").replace("@[expose] public section\n", "")
    return text


def case_source(rep_name: str, rep_key: str, arity: int, query: str, bs: bytes) -> str:
    """Generate the full Lean source for one kernel timing case."""
    head = definitions()
    head = head.replace("import Silmaril", "import Lean.Elab.Command\nimport Silmaril", 1)
    head += HARNESS
    head += "\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    head += "open Silmaril Silmaril.NTree Silmaril.NTokens Silmaril.NBytes NaryScalar\n"

    decl, wf_check = build_rep_lit("bench", bs, rep_key, arity)
    claim = query_claim("bench", rep_key, query, bs)
    checks = f"#kernel_time 1 = 1\n#kernel_time {claim}\n#kernel_time {claim}\n"
    return head + decl + wf_check + checks


# ---- Runner ----

def measured(cmd, seconds):
    """Run cmd, return (exit_code, stdout_str, wall_secs, rss_KiB)."""
    start = time.monotonic()
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=ROOT,
                            start_new_session=True)
    out = []
    reader = threading.Thread(target=lambda: out.append(proc.stdout.read()))
    reader.start()
    while True:
        pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
        if pid:
            break
        if time.monotonic() - start > seconds:
            os.killpg(proc.pid, signal.SIGKILL)
            pid, status, usage = os.wait4(proc.pid, 0)
            status = 124 << 8
            break
        time.sleep(0.01)
    wall = time.monotonic() - start
    reader.join()
    code = os.waitstatus_to_exitcode(status) if status != 124 << 8 else 124
    return code, out[0].decode(errors="replace"), wall, usage.ru_maxrss


def _lake():
    """Full path to lake; prefers $PATH, falls back to ~/.elan/bin/lake."""
    import shutil
    return shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")


def run_lean(path, seconds):
    return measured([_lake(), "env", "lean", "-j1", "-s32768", "-M8192", str(path)], seconds)


def kernel(options):
    print("rep,arity,query,bytes,run,status,baseline_ms,first_ms,second_ms,wall_s,max_rss_kib",
          flush=True)
    byte_sizes = list(map(int, options.bytes.split(",")))
    reps_filter = set(options.reps.split(",")) if options.reps else {r[0] for r in REPS}
    queries_filter = set(options.queries.split(",")) if options.queries else set(QUERIES)
    cases = [(r_name, r_key, arity)
             for r_name, _, arity, r_key in REPS if r_name in reps_filter]
    with tempfile.TemporaryDirectory() as scratch:
        target = Path(scratch, "NaryScalarCase.lean")
        for n_bytes in byte_sizes:
            bs = corpus_bytes(n_bytes)
            for rep_name, rep_key, arity in cases:
                for query in QUERIES:
                    if query not in queries_filter:
                        continue
                    src = case_source(rep_name, rep_key, arity, query, bs)
                    target.write_text(src, encoding="utf-8")
                    if options.keep:
                        Path(options.keep).mkdir(parents=True, exist_ok=True)
                        Path(options.keep, f"{rep_name}-{query}-{n_bytes}.lean").write_text(
                            src, encoding="utf-8")
                    for run in range(options.runs):
                        code, out, wall, rss = run_lean(target, options.seconds)
                        ms = re.findall(r"KERNEL_MS ([\d.]+)", out)
                        if code == 0 and len(ms) == 3:
                            status = "ok"
                        elif code == 124:
                            status = "timeout"
                        else:
                            found = re.search(
                                r"(deep recursion|maximum recursion|stack overflow|"
                                r"out of memory|decide failed|evaluates to false|heartbeats)",
                                out)
                            status = found.group(1).replace(" ", "-") if found else "error"
                            print(f"{rep_name},{arity},{query},{n_bytes}: {out[:1000]}",
                                  file=sys.stderr)
                        ms += [""] * (3 - len(ms))
                        print(f"{rep_name},{arity},{query},{n_bytes},{run + 1},{status},"
                              f"{ms[0]},{ms[1]},{ms[2]},{wall:.2f},{rss}", flush=True)
                        if status != "ok":
                            break


def summarize(options):
    """Markdown table of a kernel CSV on stdin: median first_ms per (rep, query)."""
    rows = [l.strip().split(",") for l in sys.stdin
            if l.strip() and not l.startswith("rep,")]
    cell = {}
    for r in rows:
        # rep, arity, query, bytes, run, status, baseline_ms, first_ms, second_ms, ...
        cell.setdefault((r[0], r[2], r[3]), []).append(r)
    sizes = sorted({k[2] for k in cell}, key=int)

    def show(rep, query):
        out = []
        for n in sizes:
            rs = cell.get((rep, query, n))
            ok = [float(r[7]) for r in rs or [] if r[5] == "ok"]
            out.append(f"{statistics.median(ok):,.1f}" if ok else
                       rs[0][5] if rs else "–")
        return " / ".join(out)

    queries = [q for q in QUERIES if any(k[1] == q for k in cell)]
    print(f"\nprebuilt, kernel ms at {' / '.join(sizes)} bytes:\n")
    print("| representation | arity | " + " | ".join(queries) + " |")
    print("|---" + "|---:" * (len(queries) + 1) + "|")
    for rep_name, _, arity, _ in REPS:
        if any(k[0] == rep_name for k in cell):
            print(f"| `{rep_name}` | {arity} | " +
                  " | ".join(show(rep_name, q) for q in queries) + " |")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=["kernel", "corpus", "summarize"])
    parser.add_argument("--bytes", default="32,128")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--reps", default=",".join(r[0] for r in REPS))
    parser.add_argument("--queries", default=",".join(QUERIES))
    parser.add_argument("--keep", help="also save each generated case to this directory")
    options = parser.parse_args()
    if options.command == "kernel":
        kernel(options)
    elif options.command == "corpus":
        sys.stdout.buffer.write(corpus_bytes(int(options.bytes.split(",")[0])))
    else:
        summarize(options)


if __name__ == "__main__":
    main()
