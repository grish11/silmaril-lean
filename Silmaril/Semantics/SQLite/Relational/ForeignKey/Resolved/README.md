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

## Scope of the index scan proof

The pinned [sqlite3FkLocateIndex](../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L138049-L138116)
has three paths.

* Lines 138049–138062 accept a one-column rowid alias by omission or
  declared name. Lines 138070–138085 select a primary index in order for
  other implicit references. The adapter takes these cases from
  `primaryKey?`, including a clustered key without a separate index.
* Lines 138070–138071 require matching arity, uniqueness and no partial
  predicate. Lines 138093–138105 exclude expression terms and check
  effective against declared collations, with BINARY as the default.
* Lines 138107–138116 search the requested names for each index column.
  The resulting child mapping is in index order. The adapter keeps pairs
  in FK order. Including an indexed rowid PK twice in `candidates` does
  not affect the existence test.

`eligible_iff_scan` equates the adapter's permutation and collation test
with these arity, folded-name membership and collation conditions for a
single column-only candidate. It assumes a well-formed table, resolved
names and distinct **candidate** positions. It does not verify C execution
or the index chosen when multiple candidates qualify.

Distinct candidate positions matter. SQLite restarts the search at the
first requested name for every term. In 3.54.1 this control prepares
successfully, although the adapter rejects the repeated index terms.

```sql
PRAGMA foreign_keys=ON;
CREATE TABLE p(a,b);
CREATE UNIQUE INDEX k ON p(a,a);
CREATE TABLE c(x,y,FOREIGN KEY(x,y) REFERENCES p(a,b));
EXPLAIN INSERT INTO c VALUES(NULL,NULL);
```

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
