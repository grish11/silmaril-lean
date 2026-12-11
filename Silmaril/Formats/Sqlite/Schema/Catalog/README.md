# Ordered SQLite catalog observations

[SQLite Database File Format §§1.2, 1.6, 2.1 and 2.6](https://www.sqlite.org/fileformat.html)
specifies the header, b-trees, records and the schema table rooted at page 1.
`Stored` keeps the signed rowid and the decoded `type, name, tbl_name, rootpage, sql`
in key order. Equality distinguishes gaps, spelling, NULL versus zero, NULL versus empty
SQL, and root relocation. SQLite may normalize or rewrite SQL before storing it.
This observation preserves neither the original input nor byte-level record identity
(serial types, varint widths, cell offsets, padding). The implicit schema table has
no row of its own.

## Contract

`RepresentsAt` requires [TableTree](../../Integrity/Tree/Defs.lean) at root 1,
UTF-8, format 1–4 and one complete five-field record per cell. Roots are NULL,
zero or 2 through the authoritative count. Type strings are unrestricted.
`Represents` existentially hides the header. `read?_iff` proves both directions
using the existing header contract and walker theorem. Varints and record
decoding remain the [layout contract's](../../Integrity/Layout/Defs.lean) primitives.

* `false` admits the walker's leaf and interior trees. It inherits its rollback,
  geometry, count, depth, ordering, local payload and leaf freeblock restrictions.
  Bytes beyond the logical length are allowed. Object trees are not walked.
* `true` requires a single schema leaf, regardless of database size.
  `RepresentsAt.single_iff` gives the exact restriction and `read?_widen`
  preserves every row. `RepresentsAt.transfer` uses equality of **decoded**
  table page reads in range and a common scoped header. Only page 1 must agree
  in the single-leaf case.
* `Stored.textRows?` projects to [Integrity.SchemaRow](../../Integrity/Model/Defs.lean)
  when every row has a numeric root and text SQL. It forgets rowids. A NULL SQL
  automatic index stops this projection. Neither reader drops unknown objects.

These results concern catalog observations only. Failure is inconclusive.
Success does not certify DDL, object names, root kinds, uniqueness, ownership,
freelist integrity, a consistent host snapshot or crash recovery.
[LeafCatalog](../../File/LeafCatalog/README.md) has separate packed-file and
table-content requirements. Its readback theorem does not assert equivalence
to this class. [WholeImage](../../Integrity/WholeImage/README.md) checks other
physical obligations. No admission policy changes.

## Checks

Run `lake build --wfail +Silmaril.Formats.Sqlite.Schema.Catalog.Checks`.
The evaluated checks compare all fields with stock SQLite, including a STRICT
rowid alias, an automatic UNIQUE index, a partial expression index, a clustered
primary key, a view and a trigger. Two additional views split the catalog
across two leaves. The existing 40-table [interior fixture](../../Integrity/Interior/data/README.md)
has a freeblock on page 51 and is outside this class.

To reproduce the two positive fixtures, use the stock 3.54.1 shell built as
in the linked fixture instructions. Run from this directory with `OUT`
pointing to an empty directory.

```sh
sqlite3 -batch "$OUT/mixed.db" < data/mixed.sql
cp "$OUT/mixed.db" "$OUT/interior.db"
sqlite3 -batch "$OUT/interior.db" 'CREATE VIEW v0 AS SELECT a, b FROM t;
CREATE VIEW v1 AS SELECT a, b FROM t;
SELECT rowid,type,name,tbl_name,rootpage,quote(sql) FROM sqlite_schema ORDER BY rowid;
PRAGMA integrity_check;'
(cd "$OUT" && sha256sum mixed.db interior.db)
```

```text
71e9fec48cbe6a082fbb4bddffadc81eb4e1855b839aa3beb11d03ced5db4e6e  mixed.db
d2ff5a28e2e51779a674ab92b1b32df2beb5b3fba759d8ab48331104f5521e91  interior.db
```
