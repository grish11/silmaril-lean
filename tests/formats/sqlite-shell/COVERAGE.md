# Native SQLite shell coverage

This matrix concerns one logical database and one connection at a time. Each
script reads stdin to EOF. Reopen checks start a fresh process after the first
one exits. ATTACH/DETACH, VFS switching, WAL and concurrent connections are
outside this suite. See the [query-family inventory](../../../docs/projects/sqlite-query-coverage.md)
for library and proof coverage.

## Executable baseline

| Revision | Entry point | Observed boundary |
|---|---|---|
| main `e57bad28886473b84116ce8da533ef82b0658348` | [Reader and creator](../../../tools/sqlite-lean/SqliteLean.lean) | `create`, `schema`, `query` on the fixed two-page STRICT `sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL)` image. `session` exits 2. |
| [#9640](https://github.com/hiloopai/silmaril-lean/pull/9640) `00949e05d5a80dbaf0b6428bd8b795d5e113a825` | `session FILE` | Adds [WriteProfile](../../../Silmaril/Formats/Sqlite/WriteProfile/Defs.lean) edits and transactions. Implicit schema, one JSON event per statement. A write to `:memory:` creates a literal file at this revision. |
| [#9900](https://github.com/hiloopai/silmaril-lean/pull/9900) `e528e1a80c62a00e411d5f596edbaeb004ca96d1` | `Session.WritableAdapter.Checks` | Library only. The VM scans, inserts with a fresh rowid and deletes by rowid. Faults preserve the committed store. No shell wiring, UPDATE, SQL transaction boundaries or explicit-key constraint layer. |

The [existing reader tests](check.py) cover signed widths, exact image capacity,
schema, malformed images, sidecars, unsupported SQL and exit status.
The 14 tests in #9640 check session events against literals and use SQLite
to inspect persisted files. The new [runner](check_matrix.py) also executes
the SQL scripts in SQLite, including statements that fail. Each engine is
checked against the same fixture observations on its own database.

## Fixture matrix

`ORACLE` means upstream SQLite matched the fixture. `PASS` identifies the
Lean operation checked. `GAP` means the selected profile does not test that
session script on Lean. Profiles are explicit. A broken or missing command
in a required case fails the run.

| Fixture | SQLite observations | main reader | #9640 file session |
|---|---|---|---|
| `statement-abort` | Integer above 2⁵³, NULL update of an absent vs present key, duplicate primary key, surviving transaction, commit, rollback without BEGIN | Committed rows and rowid lookup | PASS |
| `rollback-and-eof` | Pending UPDATE and DELETE, rollback, descending projection with LIMIT/OFFSET, empty seek, uncommitted deletion discarded on close | Committed rows and rowid lookup | PASS |
| `savepoints` | Nested SAVEPOINT, repeated ROLLBACK TO the same target, RELEASE of the outermost savepoint commits | GAP | GAP |
| `typed-ddl` | CREATE TABLE, INTEGER, REAL, Unicode TEXT with a quote and semicolon, NULL, empty TEXT vs empty BLOB, binary 00 FF 80, transactional DROP and rollback | GAP | GAP |
| `secondary-index` | CREATE INDEX, forced INDEXED BY lookup with duplicate keys, UPDATE and DELETE maintenance, lookup of the new key after reopen | GAP | GAP |

Every SQLite file is reopened read-only for exact `integrity_check` output
and ordered rows. For both supported file scripts the runner independently
checks Lean's image with upstream SQLite, the Lean reader and a second Lean
session. The reader checks alone say nothing about Lean write support.
A primary-key lookup uses [SeekRowid](../../../Silmaril/Formats/Sqlite/Shell/Defs.lean).
Secondary-index execution and a Lean integrity pragma remain gaps. No crash
recovery or physical query plan is asserted.

## Oracle and reproduction

Use Linux x86-64, Python 3 and the pinned [Lean toolchain](../../../lean-toolchain)
(4.37.0-nightly-2026-11-05, `67dafde474fbaf278d6d7f822068549bf6e532fa`).
The shared `check.oracle` verifies both [SHA-256 hashes](../../../corpus/elf/sqlite/x86_64/SHA256SUMS)
and sets the library path only for the oracle. The [receipt](../../../corpus/elf/sqlite/x86_64/receipt.json)
records the compiler, flags and [3.54.1 amalgamation](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip)
(SHA-256 `0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9`).
The runner requires this exact `sqlite_source_id()`.

```text
2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
```

Only the tests invoke upstream SQLite. The oracle uses `-quote -header`
to distinguish text, binary, NULL and numeric cells, including column names
for empty results. It checks `changes()`, diagnostics by input line and exit
status. The file adapter checks ordered JSON events, SQL, column names,
integer types, change counts, error categories, stderr and exit status.

Run from the repository root with the runner present.

```sh
lake build --wfail sqlite_lean +Silmaril.Cli.Spec.LeanSqliteShell.Thms
python3 -I tests/formats/sqlite-shell/check.py
python3 -IB tests/formats/sqlite-shell/check_matrix.py
```

For the two PR baselines use separate checkouts. Keep the runner on this
branch and pass the path to the executable under test.

```sh
runner="$PWD/tests/formats/sqlite-shell/check_matrix.py"
git fetch origin pull/9640/head pull/9900/head
git worktree add --detach ../sqlite-9640 00949e05d5a80dbaf0b6428bd8b795d5e113a825
git worktree add --detach ../sqlite-9900 e528e1a80c62a00e411d5f596edbaeb004ca96d1
(
  set -e
  cd ../sqlite-9640
  lake build --wfail sqlite_lean +Silmaril.Cli.Spec.LeanSqliteShell.Thms
  python3 -I tests/formats/sqlite-shell/check.py
  python3 -I tests/formats/sqlite-shell/check_session.py
  python3 -IB "$runner" --profile file --shell .lake/build/bin/sqlite_lean
)
(cd ../sqlite-9900 && lake build --wfail +Silmaril.Machine.SQLite.Session.WritableAdapter.Checks)
```
