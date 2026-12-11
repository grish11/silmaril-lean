# Resolved schemas from page observations

Fix a [language and resolved AST](../../../../../Semantics/SQLite/Relational/Schema/Resolved/Defs.lean)
and one deterministic `Resolver`. The output `Bound` pairs the [ordered catalog](../README.md)
with that AST. The pair distinguishes changes of rowid, root or stored spelling even
when the logical projection is unchanged. The resolver sees the schema format and all
rows together. This reader supports only UTF-8. Any other interpretation inputs must
be fixed in the closure. Use separate envelopes for incompatible interpretations.

## Recognition

* `RepresentsSchema` requires one exact logical file, agreement with every successful
  [full-page observation](../../../../../Prelude/Pages/Read/Defs.lean), the declared
  dense count, and `RepresentsAt`. The latter checks the supplied
  `Integrity.Header` fields against the file, including the header count and
  matching change and version counters. Geometry places those fields on page 1.
  See [SQLite file format](https://www.sqlite.org/fileformat.html).
* `readSchema?_iff` is sound and complete on consistent sources with the
  supplied count. The proof reconstructs the exact extent and proves byte
  agreement and uniqueness by page number and offset. `schema_readable_iff`
  projects to the readable domain. Equivalent observations give identical
  results for a fixed header. The reader cannot certify absence at every
  out-of-range address. Even for a single catalog leaf, this reference
  implementation allocates the whole logical image. Budget inputs separately.
* [Parsed image](../../../File/PageRead/Thms.lean) observations are consistent
  and expose the logical page count. With aligned size and count,
  `readSchema?_image_iff` applies. With exact extent, `readSchema?_image_exact`
  permits reading the bytes directly. This last result excludes trailing bytes.
* [Profile.lean](Profile.lean) supplies the common `Recognizer.Profile` on any
  backend with header and page observations. A caller may strengthen the
  consistency domain. The single-leaf profile lies below the interior-capable
  envelope. Both the pair and its logical projection have exact recognizers.
  `RepresentsSchema.unique` also compares results across these coverage choices.

## Scope of resolution

The file relation is structural. The **generic resolver** contributes a function
graph. Its determinism implies neither SQL provenance nor well-formedness.
The **concrete** `inline?` uses an ordered column hint and the existing
[inline checker](../../InlinePrimary/Thms.lean). Success requires one text
row and an exact whole-SQL match in format 4. The expected catalog is exactly
one table entry. This admits an INTEGER rowid alias or a STRICT WITHOUT ROWID
primary tree. An indexed rowid key needs a companion and is excluded.
`inline?_evidence` and `inline?_complete` relate recognition in both directions
to the existing elaboration and singleton entry condition. The logical schema
satisfies `Schema.WF`. The root number is in range. Its actual tree family,
contents and ownership remain separate checks.

The following extensions should preserve the same raw observation.

| Layer | Reuse and coverage needed |
| --- | --- |
| Syntax | Keep exact stored SQL and NULL. Use source spans or a trace for declaration order, spelling and inline versus table constraints. Lemon grammar acceptance alone gives no binding. |
| Tables | Use [PrimaryDeclaration](../../PrimaryDeclaration/Thms.lean) for ordered terms, inline DESC and table-level source evidence. Preserve typing mode, layout, allocation, column order, nullability, defaults, generation, checks, comparison metadata and constraint slots. Bind foreign keys with the separate resolved FK model. |
| Indexes | Use ordered column or expression terms, uniqueness, origin and optional predicates. Check coalesced or reserved automatic slots, owner and root family. |
| Other objects | Keep view output and query, trigger event, target, guard and step order, virtual module arguments, shadow and internal roles. Unsupported declarations remain available in raw reads. A complete resolver must decline if it cannot account for them. |
| Physical binding | Match all expected entries to catalog rows with multiplicity and SQLite namespace rules. Check rootless fields, tree families and ownership on the same image. Logical entry enumeration need not follow physical rowid order. |

Neither the adapter nor its proofs change CLI admission. They give no guarantees
about concurrent reads, WAL selection, atomic commit, durable writes or host recovery.

## Checks

Run `lake build --wfail +Silmaril.Formats.Sqlite.Schema.Catalog.Paged.Profile +Silmaril.Formats.Sqlite.Schema.Catalog.Paged.Checks`.
The evaluated regression uses an ordinary file made with the same stock SQLite
3.54.1 shell as the parent topic. To regenerate, run in an empty directory.

```sh
sqlite3 -batch clustered.db 'PRAGMA page_size=512; PRAGMA auto_vacuum=none;
CREATE TABLE "t"("k" INT PRIMARY KEY DESC) STRICT, WITHOUT ROWID;
SELECT rowid,* FROM sqlite_schema;
PRAGMA integrity_check;'
sha256sum clustered.db
```

SHA-256 is `050ece00ff71d70d821d3356d9332d37d36f216c0b9088b327ed127930ab9b1f`.
