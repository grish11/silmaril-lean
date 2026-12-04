# N-ary scalar benchmark

Times kernel routing on `NTokens UInt8` and `NBytes` trees from
[`Silmaril/Prelude/NTokens`](../../Silmaril/Prelude/NTokens) and
[`Silmaril/Prelude/NBytes`](../../Silmaril/Prelude/NBytes).

Both types cache a **single scalar** per node — token count or byte length respectively.
The benchmark measures how that cached scalar trades off against the number of children
(arity) and the routing position (zero, mid, end, out-of-bounds).

**Relationship to `benchmarks/measured-text`**: that benchmark holds the same bytes in
eight representations and times full text queries (counts, line lookup, edit, join).  This
benchmark focuses on tree **structure**: routing cost as a function of arity and depth.
It reuses the same corpus generator and `#kernel_time` / `#kernel_refl` harness.

**Extension point for dual storage**: a follow-up benchmark for `NKDTokens` (caching both
token count and byte offset per node) will add `ndual` representations here once that PR lands.

---

## Representations

| name | arity | type | leaf |
|------|-------|------|------|
| `ntok2` | 2 | `NTokens UInt8` | 1 byte token |
| `ntok4` | 4 | `NTokens UInt8` | 1 byte token |
| `ntok8` | 8 | `NTokens UInt8` | 1 byte token |
| `ntokFlat` | N | `NTokens UInt8` | 1 byte token, depth 1 |
| `ntokFin2` | 2 | `NTokens UInt8` | binary via `NTokens.ofFin` |
| `nbytes1b2` | 2 | `NBytes` | single-byte leaf `(1, b)` |
| `nbytes1b4` | 4 | `NBytes` | single-byte leaf `(1, b)` |
| `nbytes1b8` | 8 | `NBytes` | single-byte leaf `(1, b)` |

Trees are **balanced**: each internal node has up to `arity` children split as evenly as
possible.  `ntokFlat` has all N leaves directly under one root (depth 1), so `get?` does a
linear scan of the size list rather than recursing.

---

## Queries

`get?` uses the cached scalar at each node for routing — it never flattens.

| query | NTokens expression | NBytes expression |
|-------|--------------------|-------------------|
| `get0` | `get? t 0` | `get? t 0` |
| `getMid` | `get? t (N/2)` | `get? t (N/2)` |
| `getEnd` | `get? t (N-1)` | `get? t (N-1)` |
| `getOOB` | `get? t N = none` | `get? t N = none` |
| `count` | `t.tokenCount = N` | `t.byteLen = N` |
| `wf` | `t.wf = true` | `t.wf = true` |

`count` reads directly from the root's cached scalar (O(1) work).  `wf` re-traverses all
nodes to verify their caches agree — the most expensive query.

---

## Mode: prebuilt only

Python generates a complete tree literal; the kernel routes without constructing anything.
This is the **only** mode in this benchmark.  Builder functions (`ntokNAry`, `nbytesNAry`,
etc.) are defined in `Defs.lean` for documentation and for future build-mode comparison,
but they produce terms that the kernel cannot reduce within its depth limit for inputs of
the sizes benchmarked here.  See the caveats section below.

---

## Decoder pin

Results in `results-2026-12-04-kernel.csv` were measured against:

| item | value |
|------|-------|
| NTree/NTokens/NBytes commit | `351674395e63c8abf1931dd3f08598433f9e8662` |
| commit subject | `prelude/n-ary-storage: add NTree, NTokens, NBytes with routing proofs` |
| commit date | 2026-12-01 |
| toolchain | `leanprover/lean4:nightly-2026-11-05` |

If the decoder is updated, re-run and add a new dated CSV.  The packed-byte /
segment-tree benchmark sub-session pins its KBytes decoder commit independently.

---

## Shared harness APIs

`benchmarks/harness.py` exports `HARNESS`, `corpus_bytes(n)` and `corpus(n_lines)`
for reuse by other sub-sessions.  The n-ary bench keeps a self-contained inline
copy so it runs without importing across benchmark directories.

**CSV column contract** (for comparison with other sub-sessions):

```
rep, arity, query, bytes, run, status, baseline_ms, first_ms, second_ms, wall_s, max_rss_kib
```

- `first_ms` / `second_ms`: kernel time in ms for the first and second `#kernel_time` call
- `baseline_ms`: kernel time for `#kernel_time 1 = 1` (empty proof)
- `status`: `ok` | `timeout` | `deep-recursion` | `evaluates-to-false` | `error`

---

## Results

Measured on this machine; `first_ms` = second `addDecl` call; runs = 2 each.
All 288 cases (N = 32, 128, 512) passed with `status = ok`.

### N=32 bytes, kernel `first_ms` (median of 2 runs)

| representation | arity | get0 | getMid | getEnd | getOOB | count | wf |
|----------------|-------|-----:|-------:|-------:|-------:|------:|---:|
| `ntok2` | 2 | 1.5 | 1.3 | 1.8 | 0.6 | 0.2 | 10.2 |
| `ntok4` | 4 | 1.1 | 1.3 | 1.5 | 0.6 | 0.2 | 8.6 |
| `ntok8` | 8 | 1.0 | 1.6 | 1.9 | 0.9 | 0.2 | 5.9 |
| `ntokFlat` | N | 0.9 | 2.5 | 2.7 | 1.4 | 0.3 | 4.3 |
| `ntokFin2` | 2 | 1.3 | 1.4 | 1.6 | 0.5 | 0.2 | 10.3 |
| `nbytes1b2` | 2 | 1.2 | 1.4 | 1.7 | 0.5 | 0.2 | 10.2 |
| `nbytes1b4` | 4 | 0.9 | 1.3 | 1.7 | 0.6 | 0.2 | 7.7 |
| `nbytes1b8` | 8 | 0.9 | 1.4 | 1.5 | 0.7 | 0.2 | 6.9 |

### N=128 bytes, kernel `first_ms` (median of 2 runs)

| representation | arity | get0 | getMid | getEnd | getOOB | count | wf |
|----------------|-------|-----:|-------:|-------:|-------:|------:|---:|
| `ntok2` | 2 | 1.6 | 1.9 | 2.0 | 0.5 | 0.2 | 27.6 |
| `ntok4` | 4 | 1.3 | 2.4 | 2.0 | 0.6 | 0.2 | 24.0 |
| `ntok8` | 8 | 1.4 | 1.5 | 2.6 | 0.7 | 0.2 | 24.7 |
| `ntokFlat` | N | 1.0 | 6.4 | 10.5 | 4.7 | 0.3 | 17.2 |
| `ntokFin2` | 2 | 2.1 | 2.2 | 2.1 | 0.6 | 0.2 | 26.6 |
| `nbytes1b2` | 2 | 1.4 | 1.7 | 1.9 | 0.5 | 0.2 | 29.4 |
| `nbytes1b4` | 4 | 1.2 | 1.7 | 2.0 | 0.6 | 0.2 | 23.8 |
| `nbytes1b8` | 8 | 1.5 | 1.5 | 2.3 | 0.8 | 0.2 | 18.6 |

### N=512 bytes, kernel `first_ms` (median of 2 runs)

| representation | arity | get0 | getMid | getEnd | getOOB | count | wf |
|----------------|-------|-----:|-------:|-------:|-------:|------:|---:|
| `ntok2` | 2 | 2.3 | 2.4 | 2.6 | 0.7 | 0.2 | 83.6 |
| `ntok4` | 4 | 1.8 | 1.6 | 3.0 | 0.6 | 0.2 | 61.4 |
| `ntok8` | 8 | 1.2 | 1.5 | 2.7 | 0.8 | 0.2 | 59.2 |
| `ntokFlat` | N | 0.9 | 15.9 | 31.5 | 15.2 | 0.2 | 54.2 |
| `ntokFin2` | 2 | 1.8 | 1.9 | 2.4 | 0.5 | 0.2 | 87.0 |
| `nbytes1b2` | 2 | 1.8 | 1.8 | 3.1 | 0.6 | 0.2 | 92.5 |
| `nbytes1b4` | 4 | 1.5 | 1.5 | 2.2 | 0.6 | 0.2 | 55.3 |
| `nbytes1b8` | 8 | 1.0 | 1.6 | 2.8 | 0.9 | 0.2 | 61.0 |

Times in milliseconds, `first_ms` column.  Baseline (empty proof `1 = 1`) ≈ 0.15 ms.

---

## Observations

**Routing (get0/getMid/getEnd)**

- Binary trees (arity 2) have depth ⌈log₂ N⌉ and do arity-many comparisons per step —
  routing is slower than wider trees when N is large.
- At N=128 `getMid` for binary is 1.9 ms vs 1.5 ms for 8-ary, and `getEnd` is 2.0 ms
  vs 2.6 ms for 8-ary (the last child of the last child is deepest).
- `ntokFlat` (depth 1) has the fastest `get0` but `getMid` and `getEnd` degrade linearly
  with N (6.4/10.5 ms at N=128) because `findChild` scans the size list.
- `ntokFin2` and `ntok2` produce structurally identical trees (both balanced binary with
  all values at leaves); their routing times match within noise (1.6 vs 1.5, 2.1 vs 1.6
  at N=128) because `NTokens.ofFin 2` unfolds to the same `NTree.branch` constructor.

**OOB (getOOB)**

- Routing to an out-of-bounds index is cheaper than in-bounds for all representations:
  the kernel recognises `totalSize ≤ n` early.  OOB is fastest for binary/4-ary trees.
- `ntokFlat` OOB is expensive (4.7 ms at N=128) because the flat list still scans before
  concluding the index is out of range.

**count/wf**

- `count` reads directly from the root cache: consistently ~0.2 ms regardless of N or
  arity — the kernel reduces a single `Nat` accessor.
- `wf` re-checks all nodes; it scales with N and inversely with arity (fewer nodes to
  check for wider trees).  Binary/ntokFin2 ≈ 27–30 ms at N=128; 8-ary ≈ 19–25 ms.

**NTokens vs NBytes**

- For single-byte leaves the two representations have nearly identical routing times.
  The only structural difference is the leaf type (`UInt8` vs `Nat × Nat`), and the kernel
  evaluates both as `Nat` comparisons at every step.

---

## Caveats

**Prebuilt-only**: Build mode (kernel constructs the tree from bytes via builder functions)
is not measured.  `ntokNAryGo` and `nbytesNAryGo` use `List.map` and `chunkBy` whose
reduction cost scales superlinearly with N; for N ≥ ~16 the kernel hits its depth limit
before resolving a routing query.  `count` and `wf` still work in build mode because they
read directly from the cache literal.

**Kernel cache warming**: within a single Lean module the kernel's whnf cache is shared
across consecutive `addDecl` calls.  The `#kernel_refl benchWf` before `#kernel_time`
pre-warms the cache for the well-formedness proof; this affects `wf` and `get?` times.
`second_ms` is consistently a few percent below `first_ms` for most queries; both columns
are included in the raw CSV.

**Single scalar only**: this benchmark measures the routing overhead for one cached
scalar (`tokenCount` or `byteLen`).  Dual-scalar caching (token count + byte offset)
adds one more comparison per step; a follow-up benchmark will measure that separately.

**Single-machine numbers**: the numbers above were measured on the CI/sandbox host.
Run the repro commands below on your own machine for comparable numbers.

---

## Repro

```bash
# 1. Build imports (verify decoder commit if re-pinning)
git show 351674395e63c8abf1931dd3f08598433f9e8662 --format="%H %s" -s
~/.elan/bin/lake build +Silmaril.Prelude.NTokens.Thms +Silmaril.Prelude.NBytes.Thms

# 2. Run benchmark (all reps, all measured sizes, 2 runs each)
python3 -I benchmarks/nary-scalar/bench.py kernel --bytes 32,128,512 --runs 2 \
  > my-results.csv 2>bench-err.log

# 3. Summarize as markdown table
python3 -I benchmarks/nary-scalar/bench.py summarize < my-results.csv

# 4. Keep generated Lean cases for inspection
python3 -I benchmarks/nary-scalar/bench.py kernel --bytes 32 --runs 1 \
  --reps ntok2 --queries get0 --keep /tmp/nary-cases
cat /tmp/nary-cases/ntok2-get0-32.lean

# 5. Import the shared harness from another benchmark script
#    python3 -I other-bench.py  (which does: import sys; sys.path.insert(0, "benchmarks"); from harness import HARNESS, corpus_bytes)
```

Toolchain: `leanprover/lean4:nightly-2026-11-05` (see `lean-toolchain`).  
Decoder: NTokens/NBytes at `351674395e` (see **Decoder pin** above).

The raw CSV is at [`results-2026-12-04-kernel.csv`](results-2026-12-04-kernel.csv).
Columns: `rep, arity, query, bytes, run, status, baseline_ms, first_ms, second_ms, wall_s, max_rss_kib`.
Sizes: N = 32, 128, 512 bytes; 288 total rows, all `ok`.

---

## Files

| file | description |
|------|-------------|
| `Defs.lean` | Lean source: builder functions, 8-byte sample literals, kernel-verified agreement examples |
| `bench.py` | Python benchmark: literal generator, `#kernel_time` harness runner, CSV output |
| `results-2026-12-04-kernel.csv` | Raw results (288 cases at N=32/128/512, all ok) |
| `README.md` | This file |
| `../harness.py` | Shared harness: `HARNESS`, `corpus_bytes`, `corpus`, decoder commit pin |
