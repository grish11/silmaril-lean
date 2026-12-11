# Resolving a primary key while retaining its declaration form

Import [PrimaryDeclaration.Thms](Thms.lean).
[Definitions](Defs.lean) · [Proofs](../../../../Proofs/Formats/Sqlite/Schema/PrimaryDeclaration.lean) ·
[Resolved tables](../../../../Semantics/SQLite/Relational/Schema/Resolved/Defs.lean)

## Structural contract

```lean
resolve (fmt : Nat) (owner : String) (cols : InlinePrimary.Columns)
    (c : Clause cols.length) : Except Stop (Resolution fmt owner cols c)
```

The input describes one ordinary STRICT table in schema format 4, with
supplied columns in declaration order, optional explicit NOT NULL,
implicit BINARY collation and just one primary constraint. Use
`Clause.onColumn` for an inline key attached to a column position.
Use `Clause.onTable` for a nonempty `Key (Ordered String)` in constraint
order. Directions are effective ASC/DESC. The clause records the
organization through `TreeKind` (.table for rowid, .index for WITHOUT ROWID).

For a successful result `r`, the central law is

```lean
r.terms : List.Forall₂ (Binds cols) (c.terms cols).columns r.key.columns
```

At each ordinal, a column's ASCII-folded name matches the term iff its
position equals the resolved position. Collation and direction agree
exactly. The resolver looks up each named term once. Consumers reuse
`r.key` and `r.table L` for any expression/statement language L.
`r.distinct` excludes repeated positions. `r.selected` and `r.unique`
identify the unique successful result for the same inputs. `r.wf` gives
`Resolved.Table.WF`. Use `r.alias_iff`, `r.alias_key`, `r.indexed` and
`r.clustered` for the layout, effective primary key and expected entries.

Stops distinguish format, invalid or reserved owner, invalid or ambiguous
column declarations, unknown key names, nonbinary terms and repeated
positions. The structural input has no representation of extra constraints,
AUTOINCREMENT, conflict policies, defaults, expressions or generated columns.
A source adapter must refuse these before constructing this fragment.

## Checking the original table declaration

```lean
checkTable (fmt : Nat) (row : Integrity.SchemaRow) (cols : InlinePrimary.Columns)
    (tree : TreeKind) (terms : Key (Ordered String)) :
    Except TableStop (TableCheck fmt row cols tree terms)
```

Keep the original row. Supply columns, tree kind and named terms as
**untrusted hints**. For example, for columns a, v, b, a clustered
`PRIMARY KEY("B" DESC, "A")` has tree `.index` and terms
`⟨⟨"B", "binary", .desc⟩, [⟨"A", "binary", .asc⟩]⟩`.
An identifier hint must match the source spelling exactly. Only the
later column lookup folds it. There is no search for candidate DDL.

| For a successful result e | Guarantee |
|---|---|
| `e.owner` | Table row with matching tbl_name and name, numeric root above 1 |
| `e.identity` | `String.ofList e.trace.chars = row.sql` |
| `e.covers` | `Source.Covers false (Source.atoms row.name cols tree terms) row.sql.toList` |
| `e.resolves` | `resolve fmt row.name cols (.onTable tree terms) = .ok e.resolution` |
| `e.resolution.terms`, `e.resolution.wf L` | Ordered name binding and well-formed table as above |
| `e.selected` | The checker returns e for these inputs |

The [source checker](Source/Defs.lean) takes character slices from
row.sql. Width hints alone carry no evidence. Each slot must match
its expected spelling. The trace keeps raw lexemes, gaps and trailing
whitespace, including the distinction between omitted and explicit ASC.
The inductive `Covers` relation accounts for every character and requires
a separator between adjacent words or names. This prevents splitting
`PRIMARYKEY` into two keywords. The terminal rule accepts only whitespace.

The accepted form has CREATE TABLE, the declared columns, one final
PRIMARY KEY list, then STRICT and optionally `, WITHOUT ROWID`.
Each column uses one of the six STRICT types and optionally NOT NULL.
Terms have optional ASC or DESC. Keywords and type names may vary in
ASCII case. Spaces, tabs, CR and LF are supported. Names use the
[simple identifier and type vocabulary](../../File/LeafCatalog/Defs.lean),
either double-quoted or bare. Bare names exclude the
[pinned SQLite keywords](../../Sql/Keywords/Defs.lean).
There is no syntax for COLLATE, ON CONFLICT, comments, a semicolon,
escaped names, additional constraints or reordered table options.

`TableStop.owner` reports an invalid catalog header. `.source` reports
a mismatch or unsupported spelling. `.structural why` preserves the
resolver's refusals, including duplicate terms and forged collation
metadata. `CatalogEvidence.tableKey e` records both checks.
`CatalogEvidence.table_iff` characterizes evidence by checker success
for exactly these inputs. `CatalogEvidence.resolves` works for either
declaration form.

## SQLite 3.54.1 controls

The six files have columns `a INTEGER, v TEXT, b INT` at positions
0, 1 and 2. Column spelling in the table constraint tests name folding.

| Declaration | Rowid layout | WITHOUT ROWID key |
|---|---|---|
| Inline `a INTEGER PRIMARY KEY DESC` | Separate PK index, 0 DESC | 0 DESC |
| Table `PRIMARY KEY("A" DESC)` | Alias at 0, logical ASC | 0 DESC |
| Table `PRIMARY KEY("B" DESC, "A")` | Separate PK index, 2 DESC then 0 ASC | 2 DESC then 0 ASC |

The alias keeps DESC in `r.key`. Its `Table.primaryKey?` is ascending.
Inserting a=73 into fresh rowid tables yields rowid 73 for the alias and
1 for the indexed cases. For the composite PK, table_xinfo reports PK
ordinals 2, 0, 1 in column order. Index_xinfo lists b, a followed by
the auxiliary rowid or the payload v, depending on organization.

Only the indexed rowid layout expects a separate sqlite_schema row
(`sqlite_autoindex_t_1` for owner t). `constraint_fields` characterizes
its admissible fields for a supplied root number as root > 1 and SQL
NULL. Clustered primary keys appear in index_list without such a row.
No theorem establishes that a companion row exists or that a physical
root has the expected family. Explicit NOT NULL remains a declaration
fact even when STRICT primary-key rules imply non-null values.

[SQLite source](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
rules 39 and 68 (lines 184713 and 184795) pass different sort-order
arguments to sqlite3AddPrimaryKey (128677–128745). The table form passes
zero and retains the term's flags in the list. Clustered conversion
(129250–129298) restores the direction and can remove redundant terms.
Three more files check a repeated clustered term, a different owner
with mixed spelling and reversed terms (0 ASC, 2 DESC), and an alias
with ON CONFLICT REPLACE. The resolver refuses the repeated position.
The conflict policy leaves table_xinfo and index_list unchanged but
fails the source check. SQLite also rejects an unknown name.

## Parser and evidence boundaries

* The [point-read tokenizer](../../../../Machine/SQLite/Tokenizer/Defs.lean)
  folds words and lacks DDL punctuation. The session
  [Frame](../../../../../tools/sqlite-lean/SqliteCreate/Session/Input.lean)
  retains trimmed diagnostic SQL and a separate parser body.
  [Statement.create](../../../../../tools/sqlite-lean/SqliteCreate/Session/Database.lean)
  has no ordered table constraint or storage choice.
* [ImmutableSchema.parse](../../../../../tools/sqlite-lean/SqliteCreate/Session/ImmutableSchema.lean)
  omits inline sort direction from the returned layout and refuses the
  table constraints and clustered forms tested here. Even its private
  column parser discards UNIQUE and AUTOINCREMENT. Reusing that result
  would leave unsupported modifiers unaccounted for.
* The [pinned Lemon grammar](../../Grammar/Lemon/Pinned/Input.lean)
  distinguishes the two forms. Its productions alone do not relate
  a complete stored SQL string to a Lean declaration.

Keep the original `Integrity.SchemaRow` even on refusal.
`CatalogEvidence fmt row cols c` is separate from
`Resolution fmt row.name cols c`. For an existing
[InlinePrimary.Elaboration](../InlinePrimary/README.md) e,
`CatalogEvidence.inlineKey e` witnesses the exact row,
`CatalogEvidence.inline_sql` proves SQL equality, and
`inline_table e L` proves `(ofInline e).table L = e.table L`.

The table checker certifies the bounded token relation for the given
hints. It does not discover declarations, prove uniqueness across
different hints, establish equivalence with SQLite's parser or prove
that the row and format came from a particular image. A future DDL
adapter can suggest hints while retaining the original stored SQL.
DDL changes require fresh evidence. The session parser, runtime and
image admission are unchanged.

## Reproduce

The [stock driver](../../../../../tests/formats/sqlite-primary-declaration/check.py)
checks the source ID, reopens the files and compares catalog and PRAGMA
results. The [Lean driver](../../../../../tests/formats/sqlite-primary-declaration/Check.lean)
reads the first catalog row in each file with the shared rowid cursor
and checks the resulting layouts. Edits change terms, direction, owner,
columns, storage and suffixes. Kernel examples establish a positive
DESC alias witness and exclude ASC evidence for the same SQL. They
also exercise token boundaries and structural refusals.

```sh
set -eu
tmp=$(mktemp -d)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc "$src/shell.c" "$src/sqlite3.c" -ldl -lm -lpthread -o "$tmp/sqlite3"
lake build --wfail +Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Thms \
  +Silmaril.Formats.Sqlite.BTree.Rowid.Defs +SqliteCreate.Session.ImmutableSchema
python3 -I tests/formats/sqlite-inline-primary/check.py "$tmp/sqlite3"
python3 -I tests/formats/sqlite-primary-declaration/check.py "$tmp/sqlite3"
```
