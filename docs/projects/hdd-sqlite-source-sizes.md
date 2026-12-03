# SQLite 3.54.1 and Lean HDD store source size inventory

Read-only size measurements for two related questions:

1. **SQLite 3.54.1 full source tree** — file-size distribution of the official
   upstream source, with the vendored amalgamation identified separately.
2. **Lean HDD store sizes** — per-leaf Lean source and `.olean` byte counts for
   the pinned 4 KiB-sector SQLite ELF at the 32 KiB (37-leaf) and 2 MiB (1-leaf)
   baselines, with 128 KiB and 256 KiB partial data.

This document records existing measurements; it makes no changes to source, build
configuration, or the baseline. All sizes are raw `stat` bytes unless noted.

---

## Part 1 — SQLite 3.54.1 source tree

### Identity and verification

SQLite uses **Fossil**, not Git. There are no Git submodules, no untracked files,
and no symlinks in the released archives. The Fossil check-in hash is the
`manifest.uuid` file, which is identical to the second field of `SQLITE_SOURCE_ID`.

| Field | Value |
|---|---|
| Version | 3.54.1 |
| `SQLITE_SOURCE_ID` | `2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76` |
| Fossil check-in hash (`manifest.uuid`) | `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76` |

The two entries above are identical, confirming the archive is the genuine
3.54.1 Fossil snapshot. No Git tag or submodule path exists; Fossil is the
upstream VCS.

### What this repository vendors

The corpus pins only the **amalgamation** — a generated single-file merge that
does **not** appear in the full source tree:

| File | Bytes | SHA-256 |
|---|---:|---|
| `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c` | 9,582,521 | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h` | 695,729 | `d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c` |
| `corpus/sqlite/upstream/sqlite-amalgamation-3540100/shell.c` | 1,270,623 | `00c5cba13701f8c02771f147190aca4faacdf6f6b0def48246fc6c2af656e9ee` |
| **Archive** `sqlite-amalgamation-3540100.zip` | 2,984,000 est. | SHA-256 `0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9` |
| Archive SHA3-256 (published on `sqlite.org/download.html`) | — | `92281c86e2957f9b9305890f9ac04204caa7b677cc868dc326d942689df28e30` |

Pins are in [corpus/sqlite/releases.toml](../../corpus/sqlite/releases.toml).

### Full source archive

The full source tree, including all tests and extensions, is distributed as a
separate archive that is **not** vendored here:

| Field | Value |
|---|---|
| Archive | `sqlite-src-3540100.zip` |
| URL | `https://sqlite.org/2026/sqlite-src-3540100.zip` |
| Compressed size | 14,899,528 bytes |
| SHA-256 (measured) | `387e7f6cad4797b17848c07d453dc6606917bb356a6cfe5a3abafd38c240c71b` |
| SHA3-256 (measured) | `877c6f4996ce7adb368686bce21638de9e3d91534832ad3d9d119037d1bc22ad` |

> **Note:** `sqlite.org/download.html` publishes SHA3-256 for the amalgamation
> and autoconf bundles but **not** for `sqlite-src-3540100.zip`. Identity is
> verified here via `manifest.uuid` matching `SQLITE_SOURCE_ID`. The measured
> hashes above are the first published record for this archive.

### Extracted tree statistics

Measured from the extracted `sqlite-src-3540100/` tree. No symlinks, no
submodules, no empty files. Autoconf-generated files (`configure`, `Makefile.in`,
etc.) are included; the archive is a Fossil snapshot of everything tracked.

| Metric | Value |
|---|---|
| Regular files | 2,290 |
| Directories | 59 |
| Symlinks | 0 |
| Submodules | 0 |
| Total bytes (all regular files) | 113,150,111 |

#### File classification

| Class | Files | Bytes | Notes |
|---|---:|---:|---|
| C source (`.c`, `.h`) | 325 | 14,332,583 | Includes `shell.c`, not the amalgamation |
| Tcl source (`.tcl`) | 75 | 686,481 | |
| Test source (`.test` etc., non-binary) | 1,637 | 26,565,576 | |
| Test fuzz DB (`.db` in `test/`) | 10 | 65,627,648 | Binary; 10 files, 58.0% of total bytes |
| Documentation (`.txt`, `.md`, `.1`) | 40 | 1,766,590 | Incl. `ext/fts3/unicode/UnicodeData.txt` (1.4 MB) |
| Build system (`Makefile.in`, `configure`, etc.) | 35 | 1,333,650 | |
| Fossil metadata (`manifest*`, `VERSION`) | 4 | 192,380 | `manifest` = 192,242 B |
| Other | 164 | 2,645,203 | |

The 10 test fuzz `.db` binary files dominate total bytes but are irrelevant to
compile-time size analysis. The five largest individual files are all in this
class (> 1 MiB each).

#### Size-bucket distribution — all 2,290 regular files

| Bucket | Count | % files | Bytes | % bytes |
|---|---:|---:|---:|---:|
| `< 512 B` | 39 | 1.7% | 11,150 | 0.01% |
| `512 B – < 4096 B` | 1,022 | 44.6% | 2,253,189 | 2.0% |
| `4 KiB – < 32 KiB` | 1,018 | 44.5% | 11,340,903 | 10.0% |
| `32 KiB – < 128 KiB` | 151 | 6.6% | 9,135,653 | 8.1% |
| `128 KiB – < 1 MiB` | 47 | 2.1% | 14,272,914 | 12.6% |
| `>= 1 MiB` | 13 | 0.6% | 76,136,302 | 67.3% |
| **Total** | **2,290** | | **113,150,111** | |

**Cumulative strict thresholds:**

| Threshold | Files | % files | Bytes | % bytes |
|---|---:|---:|---:|---:|
| `< 512 B` | 39 | 1.7% | 11,150 | 0.01% |
| `< 4096 B` | 1,061 | 46.3% | 2,264,339 | 2.00% |
| `>= 4096 B` | 1,229 | 53.7% | 110,885,772 | 98.0% |

Summary: **46.3% of files are smaller than 4 KiB** but account for only 2.0% of
total bytes. The `< 512 B` class has 39 files totalling 11,150 bytes (0.01%).

#### Size-bucket distribution — excluding test fuzz `.db` files (2,280 files)

Removing the 10 binary fuzz databases (65.6 MB) gives a cleaner picture of the
textual source tree:

| Bucket | Count | % files | Bytes | % bytes |
|---|---:|---:|---:|---:|
| `< 512 B` | 39 | 1.7% | 11,150 | 0.02% |
| `512 B – < 4096 B` | 1,021 | 44.8% | 2,249,605 | 4.7% |
| `4 KiB – < 32 KiB` | 1,018 | 44.6% | 11,340,903 | 23.9% |
| `32 KiB – < 128 KiB` | 151 | 6.6% | 9,135,653 | 19.2% |
| `128 KiB – < 1 MiB` | 46 | 2.0% | 14,014,866 | 29.5% |
| `>= 1 MiB` | 5 | 0.2% | 10,770,286 | 22.7% |
| **Total** | **2,280** | | **47,522,463** | |

**Cumulative (excl. fuzz DB):**

| Threshold | Files | % files | Bytes | % bytes |
|---|---:|---:|---:|---:|
| `< 512 B` | 39 | 1.7% | 11,150 | 0.02% |
| `< 4096 B` | 1,060 | 46.5% | 2,260,755 | 4.76% |
| `>= 4096 B` | 1,220 | 53.5% | 45,261,708 | 95.2% |

The remaining 5 files ≥ 1 MiB are:
`test/window3.test` (5.2 MB), `test/randexpr1.test` (1.8 MB),
`ext/fts3/unicode/UnicodeData.txt` (1.4 MB), `test/joinD.test` (1.2 MB),
`ext/fts5/test/fts5corrupt3.test` (1.2 MB).

### Vendored representation vs full source

| Dimension | Amalgamation (vendored) | Full source (not vendored) |
|---|---|---|
| Files in repo | 3 (`.c`, `.c`, `.h`) | 2,290 (full tree) |
| Origin | Generated from `src/` | Fossil snapshot, the "urtext" |
| Compile input | Yes (single TU) | No (not built directly) |
| Hash pinned here | Yes (`releases.toml`) | No (measured above) |
| sqlite.org hash | SHA3-256 on download page | Not published on download page |
| Excludes | Tests, extensions, build scripts | Nothing (Fossil snapshot) |

---

## Part 2 — Lean HDD store: per-leaf source and `.olean` sizes

### Pinned inputs

| Input | Value |
|---|---|
| ELF artifact | SQLite 3.54.1 `libsqlite3.so`, 1,208,128 bytes |
| ELF SHA-256 | `1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660` |
| Generator | `origin/codex/hdd-generator` @ `42cb7b489459d17adf0f68f653e5465a50a4ec84` |
| Integration | `origin/codex/hdd-sqlite-integration` @ `ec2009fecfe90fd73639d3a895b6c847e7b3e2bf` |
| Lean toolchain | `leanprover/lean4:nightly-2026-11-05` (`67dafde4`) |
| Sector size | 4 KiB |
| Fanout | 4 |
| Layout | Hierarchical |
| Shared pre-built | `+Silmaril.Machine.HDD.Thms` and `+Silmaril.Formats.ELF.HeaderSlice.Thms` only |

Machine-readable timing data: [`scripts/hdd-bench/sqlite-one-leaf/timings.jsonl`](../../scripts/hdd-bench/sqlite-one-leaf/timings.jsonl) on branch `origin/codex/hdd-sqlite-one-leaf-bench`.
Full benchmark narrative: [`docs/projects/hdd-sqlite-one-leaf.md`](hdd-sqlite-one-leaf.md) on the same branch.

### Tree topology (all configs encode the same 1,208,128-byte ELF)

| Config | leaf_bytes | Modules | Leaves | Branches | Root height | Nonzero pages | Pad pages |
|---|---|---:|---:|---:|---:|---:|---:|
| **32 KiB** | 32,768 | 51 | 37 | 13 | 9 | 295 | 217 |
| **128 KiB** | 131,072 | 14 | 10 | 3 | 9 | 295 | 217 |
| **256 KiB** | 262,144 | 8 | 5 | 2 | 10 | 295 | 729 |
| **2 MiB** | 2,097,152 | 2 | 1 | 0 | 11 | 295 | 1,753 |

### Lean source bytes per leaf

Sources: `generator` records in `timings.jsonl` for totals; per-leaf values
from `docs/projects/hdd-sqlite-one-leaf.md` on `origin/codex/hdd-sqlite-one-leaf-bench`.

#### 32 KiB baseline (37 leaves, the primary baseline)

| Statistic | Leaf source (B) | Notes |
|---|---:|---|
| Min | 73,619 | Stated uniform; individual file verification not in timings.jsonl |
| p50 | 73,619 | |
| Max | 73,619 | |
| **Sum (37 leaves)** | **2,723,903** | |
| Non-leaf modules (14: 13 branches + 1 root) | 29,203 total | Avg 2,086 B each; branches/root are 2–4 KiB |
| **Grand total (51 modules)** | **2,753,106** | From `timings.jsonl` generator record |

> The per-leaf source size is stated as uniform at 73,619 B across all 37 leaves.
> Individual per-leaf `stat` sizes are not separately recorded in `timings.jsonl`;
> the uniformity claim is from the benchmark documentation and would need
> individual file measurement to confirm.

#### 2 MiB leaf (single leaf, the alternative)

| Module | Source (B) | Notes |
|---|---:|---|
| Leaf (1 module) | 2,993,312 | Single leaf covering the full 2 MiB span |
| Root (1 module) | 2,700 | Routing + range bindings only |
| **Total (2 modules)** | **2,996,012** | From `timings.jsonl` generator record |

Min = p50 = max = 2,993,312 B for the single leaf.

#### 128 KiB (10 leaves, partial data)

| Statistic | Leaf source (B) |
|---|---:|
| Min | 302,722 |
| Max | 304,893 |
| p50 | Not recorded in timings.jsonl |
| **Total (14 modules)** | **2,817,789** |

Non-leaf (3 branches + 1 root): 2,817,789 − (sum of 10 leaves) bytes.

#### 256 KiB (5 leaves, partial data)

| Statistic | Leaf source (B) |
|---|---:|
| Min | 375,429 |
| Max | 620,402 |
| p50 | Not recorded in timings.jsonl |
| **Total (8 modules)** | **2,861,941** |

Non-leaf (2 branches + 1 root): 2,861,941 − (sum of 5 leaves) bytes.

### `.olean` bytes per leaf

#### 32 KiB baseline (37 leaves)

| Statistic | Leaf `.olean` (B) | Notes |
|---|---:|---|
| Min | ≈ 67,000 | Approximate; stated as uniform |
| p50 | ≈ 67,000 | |
| Max | ≈ 67,000 | |
| **Sum (37 leaves, approx)** | **≈ 2,479,000** | |
| Non-leaf `.olean` (14 modules, approx) | ≈ 176,128 | Avg ≈ 12,581 B each |
| **Grand total (51 `.olean` files)** | **2,655,128** | Exact; from `timings.jsonl` |

> **Individual `.olean` sizes per leaf are absent from the committed inventory.**
> `timings.jsonl` records `olean_bytes_total` for the 32 KiB config (2,655,128 B,
> 51 files) but not individual file sizes. The "≈ 67,000 each" estimate is from
> the benchmark narrative; individual sizes would need to be reproduced.

#### 2 MiB leaf

| Module | `.olean` (B) | Notes |
|---|---:|---|
| Leaf | 2,050,872 | Exact; from benchmark narrative |
| Root | 17,296 | Exact; from benchmark narrative |
| **Total (2 files)** | **2,068,168** | Exact; from `timings.jsonl` |

#### 128 KiB — olean total absent

The `timings.jsonl` `generator` record for 128 KiB **does not include
`olean_bytes_total`**. The benchmark narrative estimates ≈ 2,344,000 bytes for
14 files (range per file: 63,232–233,032 bytes; approximate).

#### 256 KiB — olean total absent

The `timings.jsonl` `generator` record for 256 KiB **does not include
`olean_bytes_total`**. The benchmark narrative estimates ≈ 2,114,000 bytes for
8 files (range per file: 282,736–454,128 bytes; approximate).

### What is and is not in the committed inventory

| Quantity | 32 KiB | 2 MiB | 128 KiB | 256 KiB |
|---|---|---|---|---|
| Total source bytes | ✓ exact | ✓ exact | ✓ exact | ✓ exact |
| Per-leaf source min/max | documented as uniform | trivial (1 leaf) | ✓ range | ✓ range |
| Per-leaf source p50 | documented as uniform | trivial | ✗ absent | ✗ absent |
| Total `.olean` bytes | ✓ exact | ✓ exact | ✗ absent | ✗ absent |
| Per-leaf `.olean` min/max | ✗ absent (≈ only) | ✓ exact | ✗ absent (≈ only) | ✗ absent (≈ only) |

### Reproducing the missing inventory

To obtain exact individual source and `.olean` sizes for all configs, run the
bench against the pinned generator and integration branches with only the
narrow shared pre-built set. No private cache, no full-repo build.

```sh
# 1. Build the pinned ELF
bash tools/hdd-sqlite/build.sh build/sqlite-hdd/pilot

# 2. Pre-build shared dependencies only (not timed)
lake build +Silmaril.Machine.HDD.Thms +Silmaril.Formats.ELF.HeaderSlice.Thms

# 3. Run the leaf-layout benchmark (all four configs)
bash scripts/hdd-bench/sqlite-one-leaf/bench.sh \
    --elf       build/sqlite-hdd/pilot/libsqlite3.so \
    --out       build/hdd-bench/one-leaf \
    --samples   1 \
    --generator tools/lean-hdd/lean_hdd.py   # from origin/codex/hdd-generator

# 4. Compute per-leaf and per-module sizes from Registry.jsonl
python3 - <<'PY'
import json, os, tomllib, sys

for config, name in [("32kib", "S4096L32768"), ("2mib", "S4096L2097152"),
                     ("128kib", "S4096L131072"), ("256kib", "S4096L262144")]:
    gen_dir = f"build/hdd-bench/one-leaf/generated/{name}"
    build_dir = f"build/hdd-bench/one-leaf/build/{name}"
    if not os.path.exists(gen_dir):
        continue
    records = [json.loads(l) for l in open(f"{gen_dir}/Registry.jsonl")]
    print(f"\n=== {config} ===")
    for r in records:
        src_path = f"{gen_dir}/{r['source_path']}"
        m_parts = r['module'].split('.')
        olean_path = f"{build_dir}/{'/'.join(m_parts)}.olean"
        src_size = os.path.getsize(src_path) if os.path.exists(src_path) else -1
        olean_size = os.path.getsize(olean_path) if os.path.exists(olean_path) else -1
        print(f"  {r['kind']:10s}  {r['module']:<50s}  src={src_size:>9,}  olean={olean_size:>9,}")
PY
```

Pinned generator commit: `42cb7b489459d17adf0f68f653e5465a50a4ec84`
(branch `origin/codex/hdd-generator`). Do not modify branches #7419 or #7424.

### Notes on raw byte size vs other size concepts

- All sizes above are raw `stat` bytes (physical file size as reported by the OS).
- **Git packed size** will be smaller; Lean source files compress well (repetitive
  decimal literals). Do not substitute Git object sizes for `stat` sizes.
- **OLean files** contain compiled term representations and are not compressible
  to the same degree; their `stat` sizes are the relevant import-time cost.
- **Warm vs cold**: the import timing in `timings.jsonl` measures OS-cache-warm
  deserialization. Cold import reads all `.olean` bytes from storage; at 4 KiB
  sector granularity, an `.olean` occupying `ceil(size/4096) × 4096` bytes of
  actual storage.

### Cheap entry path for small modules

Branch and root modules are uniformly 2–4 KiB each across all leaf sizes. These
are independent artifact units well below the 4 KiB sector boundary:

- 32 KiB config: 14 non-leaf modules totalling 29,203 B source (avg 2,086 B) and
  ≈ 176,128 B `.olean` (avg ≈ 12,581 B, confirmed exact for 2 MiB root at 17,296 B)
- Each non-leaf module is independently importable after its dependency leaves
  are built; no baseline change is needed to treat them as separate units.
- For contexts where only a header proof or a single slice proof is needed, the
  first-leaf import plus `HeaderSlice.Thms` completes in ≈ 0.14 s wall at
  ≈ 547 MiB RSS (see `timings.jsonl` `firstleaf_proof` and `header_proof` records).

---

## Appendix: measurement provenance

| Item | Source |
|---|---|
| SQLite full source download | `https://sqlite.org/2026/sqlite-src-3540100.zip`, retrieved 2026-12-03 |
| Archive identity | `manifest.uuid` = `555e07ef…` matching vendored `SQLITE_SOURCE_ID` |
| SQLite source tree analysis | Extracted in sandbox, `find -type f -printf "%s\n"`, Python 3 buckets |
| Lean source / `.olean` totals | `timings.jsonl` `generator` records, `origin/codex/hdd-sqlite-one-leaf-bench` |
| Lean per-leaf source / `.olean` | `docs/projects/hdd-sqlite-one-leaf.md`, same branch |
| ELF producer | Described in [hdd-sqlite.md](hdd-sqlite.md); SHA-256 and size confirmed |
