# Rowid cursor fixtures

The rowid cursor tests read stock SQLite database images directly.
The first two fixtures use Python's `sqlite3` linked against SQLite 3.46.1.
The two fragment fixtures use the pinned SQLite 3.54.1 shell.

## `rowid-signed-overflow.db`

Generation summary:

```sql
PRAGMA page_size=512;
PRAGMA auto_vacuum=NONE;
VACUUM;
CREATE TABLE t(v TEXT NOT NULL);
```

Rows are inserted with explicit signed rowids:

- `-9223372036854775808`, `-1000`, every integer from `-80` through `80`,
  `128`, `300`, and `9223372036854775807`.
- Rowid `300` carries a 1409-byte ASCII text value (`"overflow:"` plus 1400
  digits), forcing a table-leaf overflow chain.

SQLite oracle:

- `SELECT rootpage FROM sqlite_schema WHERE name = 't'` → `2`.
- `PRAGMA page_size` → `512`.
- `PRAGMA page_count` → `12`.
- Page 2 is a table interior b-tree page; pages 10 and 11 are overflow pages.
- `SELECT rowid FROM t ORDER BY rowid` is exactly the signed rowid list above.

SHA-256: `cf43e8c8532ceeb5ed56b2bd5b112561e6d01862daa487e3e45ee8d37423ee97`.

## `rowid-page4096.db`

Generation summary:

```sql
PRAGMA page_size=4096;
PRAGMA auto_vacuum=NONE;
VACUUM;
CREATE TABLE t(v TEXT NOT NULL);
INSERT INTO t(rowid, v) VALUES
  (-2, 'minus-two'),
  (1, 'one'),
  (127, 'one-byte-boundary'),
  (128, 'two-byte-boundary');
```

SQLite oracle:

- `SELECT rootpage FROM sqlite_schema WHERE name = 't'` → `2`.
- `PRAGMA page_size` → `4096`.
- `PRAGMA page_count` → `2`.
- `SELECT rowid FROM t ORDER BY rowid` → `[-2, 1, 127, 128]`.

SHA-256: `ec93093d12b84d72d6b7d4f39a82f5c45dc34836aa37c242141524fdf2787435`.

## SQLite 3.54.1 fragment fixtures

[btreeComputeFreeSpace](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L74845)
allows the first freeblock at or after the start of the content area.
Successive blocks must be at least four bytes apart.
[checkTreePage](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83859)
checks disjoint coverage and sums gaps including the tail. Adjacent
fragments can leave a gap of four bytes. Both files pass stock
`PRAGMA integrity_check`. The Lean checks compare every surviving
rowid and record and reject mutations of the count, overlap, page
bounds and inter-block spacing.

| File | Rows | Page and offset | SHA-256 |
| --- | --- | --- | --- |
| `rowid-fragments.db` | 59 | Page 4 has gaps [162,166) and [315,316) | `d6c919fe457710e67de4ee41bd7d0f0fbbde6ceac70346e7978126a1026e4d66` |
| `rowid-first-block.db` | 62 | Page 3 has a gap [149,152) before the first block | `589b5a2e1c3ee1128849b805a28999e94c430558361cbaf17ab1920469bfe608` |

To reproduce both files on Linux, run from the repository root.

```sh
set -eu
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
a=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc -O0 "$a/shell.c" "$a/sqlite3.c" -ldl -lpthread -lm -o "$d/sql"
id='2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76'
test "$("$d/sql" -init /dev/null :memory: 'select sqlite_source_id()')" = "$id"
check() {
  file="rowid-$1.db"
  result=$("$d/sql" -init /dev/null -bail "$d/$file" "
    pragma page_size=512;
    pragma auto_vacuum=none;
    create table w(k integer primary key, b blob);
    with recursive r(i) as (values(1) union all select i+1 from r where i<$2)
    insert into w select i,zeroblob(($3)%$4+8) from r order by (i*$5)%181;
    delete from w where k%$6=0;
    pragma integrity_check;")
  test "$result" = ok
  cmp "$d/$file" "Silmaril/Formats/Sqlite/BTree/Rowid/data/$file"
}
check fragments 73 'i*53+11' 39 35 5
check first-block 82 'i*43+8' 48 43 4
lake build --wfail +Silmaril.Formats.Sqlite.BTree.Rowid.Checks
```
