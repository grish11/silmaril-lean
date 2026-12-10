# Binding foreign keys to a resolved SQLite schema

Build with `lake --wfail build +Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Examples`.

In `Silmaril.SQLite.Relational.ForeignKey.Binding`, `fromCatalog?` reads an
explicit declaration from `TableSchema.foreignKeys`. `lookup?` also accepts
an omitted parent list. Both consume the [resolved schema](../../Schema/Resolved/Thms.lean).
Supply the actual source table name. The bridge resolves names within that
database using `nameKey`. It never casts a column index by equality of widths.

`table_name` and `table_wf` justify a successful table lookup in a
well-formed schema. `bind_iff` characterizes the returned pairs by ordered
child names, the parent key and its collations, equal arity and distinct
parent positions. `parent_iff` includes primary keys with no secondary tree,
created unique indexes and constraint indexes. Hidden rowid spellings cannot
stand in for a declared name.

Use `Bound.pairs` as comparison components. The getters for the two row
types take positions in their respective **resolved** tables. A store in a
different order must supply a name-preserving projection. For a component
`k`, read the child at `k.1` and parent at `k.2.value`. `Bound.compare`
passes the parent type and effective lookup collation to the scalar
comparison. It can return a partial result. Timing, actions, diagnostic IDs,
row identity and aggregate checks stay with the consumer.

## Collation control

With [SQLite 3.54.1](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip),
run this in a fresh database with FK and trigger support. The implicit insert
succeeds. The last statement raises a foreign key mismatch. The same results
hold without the WITHOUT ROWID clause.

```sql
PRAGMA foreign_keys=ON;
CREATE TABLE p(k TEXT, PRIMARY KEY(k COLLATE NOCASE)) WITHOUT ROWID;
INSERT INTO p VALUES ('Ab');
CREATE TABLE c(x REFERENCES P);
INSERT INTO c VALUES ('aB');
PRAGMA foreign_key_check;
CREATE TABLE d(x REFERENCES P(K));
INSERT INTO d VALUES ('aB');
```

See `sqlite3FkLocateIndex` in [sqlite3.c](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c),
SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`.
Implicit lookup keeps the effective PK terms. Explicit lookup checks every
candidate term against its declared collation before reordering into FK
order. Direction does not affect equality.

This profile assumes ordinary tables, NUL-free identifiers and valid schema
metadata. It does not certify that stored values, types or index contents
agree across representations. Failed lookup returns no binding. A diagnostic
scanner must distinguish a missing table from an ineligible key before
reporting violations. Parent scans and trigger comparisons require separate
justification, especially with primary-key collation overrides.
