# SQLAR observations from a SQLite byte source

[CheckedSource](Defs.lean) is an optional pure adapter for the
[logical SQLAR core](../../../../../docs/projects/databases/sqlar-logical.md).
It takes an immutable byte source with a declared extent and two untrusted
tree annotations. It needs neither a command nor a destination path.

```lean
variable {α : Type} [PageRead.ByteSource α] [PageRead.Extent α]

rows?      : α → Trees → Option (List Row)
Represents : α → Trees → List Row → Prop
observe?   : α → Trees → Option Logical.Observations
```

1. [PageRead.readExact?](../../../../Prelude/Pages/Read/Defs.lean) reads every
   byte in the declared extent. A hole anywhere prevents projection. Import
   [File.PageRead.Defs](../../File/PageRead/Defs.lean) for the SQLite view
   instances. [View.readExact?_prefix](../../File/PageRead/Thms.lean) identifies
   that read with the sequence of visible bytes from offset zero.
2. [Rooted.checkImage](../../BTree/Rooted/Image/Defs.lean) replays both trees
   and their spills on the same UTF-8 image. The [catalog projection](../../Schema/Catalog/Assembly/Defs.lean)
   at root 1 preserves NULL SQL for automatic indexes.
   [Native.catalog?](../Native/Image.lean) recognizes the SQLAR declaration and
   selects the table root. The two page footprints must be disjoint.
3. The shared [order check](../../Integrity/WholeImage/Defs.lean) includes
   separators. [tableEntries?](../../BTree/Query/Assembly/Defs.lean) decodes
   storage slots and [Native.row?](../Native/Defs.lean) projects each to a row.
   The core handles member validity, decompression, name ordering and limits.

## Proof boundary

[rows_iff and observe_iff](Thms.lean) characterize success for the supplied
annotations. `Represents.unique` fixes both annotations and all rows for a
given source. `Represents.ordered` gives strict rowid order.
`Represents.record_replay` exhibits the payload of each member, its exact
[Record.Stream](../../Record/Stream/Thms.lean) parse with no remainder and a
byte-for-byte deparse. The five decoded storage values equal `Native.columns`
of that row. `observe_transfer` preserves successful projection across source
types at equal extent when every known byte in the extent is preserved.
Missing reads can become successful.

At fixed source, `observe_graph` identifies the reader's graph with
`Recognizer.project` of `Represents` from ordered rows to observations.
By `observe_facts`, the only fact produced is `.complete rows`.
`observe_sound` transfers a successful logical execution to any consistent
world with that fact, for any sound algorithm backend. Listing requires no
other evidence. To extract into a fresh root, supply vacancy separately and
use the [logical correspondence theorems](../Logical/Thms.lean) for the
combined observations. The proposed writes leave the inputs unchanged.

Completeness here concerns the selected table in the supplied image.
The caller is responsible for the extent and for stability throughout the
invocation. There is no host snapshot, journal or WAL interpretation,
automatic-index traversal, freelist check, whole-database integrity guarantee
or claim of equivalence to the native cursor. The checker materializes the
entire extent, replays spills and has no resource budget. Logical profiles
apply only after projection. `none` withholds evidence, without diagnosing
whether bytes were missing, annotations were wrong or storage was outside
the accepted format. It never certifies absence or an empty archive. No
command routing or runtime admission policy depends on this adapter.

## Reproduction

[Checks](Checks.lean) uses a [four-page SQLite file](data/archive.db).
The schema page has a freeblock. The table and index roots are 2 and 3.
The first table record spills onto page 4. The fixture also exercises
wrong roots, a hole, stale spill evidence and missing versus explicit vacancy.

Run the following in an empty directory with Python linked to SQLite 3.46.1.
The SHA-256 of `archive.db` is
`94c7a90ef04622ffc2b27d3a2eefd7955a874b03e779adcd70e7c3a34e6f8e87`.

```python
import sqlite3
db = sqlite3.connect("archive.db")
db.executescript("""
PRAGMA page_size=512;
PRAGMA auto_vacuum=none;
CREATE TABLE sqlar(name TEXT PRIMARY KEY, mode INT, mtime INT, sz INT, data BLOB);
INSERT INTO sqlar VALUES ('z',33188,42,600,zeroblob(600));
INSERT INTO sqlar VALUES ('a',33152,0,2,x'6869');
""")
assert db.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
db.close()
```

From the repository root, run

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Sqlite.Sqlar.CheckedSource.Thms +Silmaril.Formats.Sqlite.Sqlar.CheckedSource.Checks'
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Formats/Sqlite/Sqlar/CheckedSource/Checks.lean
lake env leanchecker --fresh Silmaril.Formats.Sqlite.Sqlar.CheckedSource.Thms
```
