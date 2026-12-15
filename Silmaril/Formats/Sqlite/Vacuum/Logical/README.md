# Logical projections of certified SQLite VACUUM replay

These adapters consume successful replay certificates, not a SQL statement or a
promise from the caller that a rebuild worked. They attach checked byte
denotations and compare row occurrences, including duplicate values and SQL
NULL, rather than sets of decoded values. Import
`Silmaril.Formats.Sqlite.Vacuum.Logical.Thms` explicitly.

| Profile | Certified observations |
| --- | --- |
| Two-root clustered | One STRICT `WITHOUT ROWID` table with primary key `(b,a)` and one BINARY ASC index `ix(v,a)`. Replay validates both complete physical assemblies and their catalog binding, typed primary keys in strict adjacent order (which implies global order and uniqueness), and secondary order and correspondence. The fixed profile uses 1024-byte pages, zero reserve, and roots `(2,3)` to `(3,4)` in the `NONE` to `INCREMENTAL` transition. |
| Dense implicit rowids | One canonical STRICT table with one `INT` column, no rowid alias or indexes, unchanged page size, zero reserve, and rollback/auto-vacuum `NONE`. Both independently resolved snapshots pass the full unlimited report. Replay preserves payloads at each sorted source position and checks the exact new one-based rowid ranks. |

`clusterReplay` and `denseReplay` imply `TopSound` for their respective
observations. `checkedCluster` returns total declared projections directly;
`checkedDense?` refuses a projection with an undefined cell on either side.
Neither equates SQL NULL to an undefined read. The clustered adapter keeps the
primary and secondary key declarations, and the dense adapter tracks implicit
rowids separately from the declared cells.

Both replays require the caller to supply the actual in-place request and
immutable pre/post bytes. Neither prepares bytes, interprets arbitrary SQL,
proves equivalence of arbitrary queries or rowid lookups, or publishes a file.
The checked writer and CLI on `main` are unchanged. Structural replay alone is
not a general dense-column totality theorem or a native pager model.

```sh
tests/formats/sqlite-vacuum/logical.sh
```

The driver builds against the pinned Lean toolchain and SQLite 3.54.1. It
compares 480 clustered rows against SQLite and checks the dense example with
payloads `7, 7, NULL` and rowids `(-9, 0, 17) → (1, 2, 3)`. The regressions
also check request refusal, primary misordering, a stale but ordered secondary
record, an incorrect pointer-map parent, a bad counter, changed payload order,
multiplicity, and undefined reads.
