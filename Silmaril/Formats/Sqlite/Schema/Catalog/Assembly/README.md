# Observing sqlite_schema in an existing assembly

[SQLite file format](https://www.sqlite.org/fileformat.html#storage_of_the_sql_database_schema)
places the catalog at root 1. `ofAssembly?` reuses the shared UTF-8
[table-cell decoder](../../../Integrity/WholeImage/Defs.lean) and
[catalog row checks](../Defs.lean). It does not walk the file again.
The argument `count` must come from the same logical image.

* `ofAssembly?_query` proves equality with the complete ordered
  [storage query](../../../BTree/Query/Assembly/Defs.lean). Separators
  participate in order checks and contribute no rows. The signed key
  conversion in `Stored.queryRows` is injective. SQL NULL remains NULL.
* `ofAssembly?_readTable` uses `WholeImage.ReadTree` from a UTF-8 image
  to identify the query at root 1 with those rows.
* `ofAssembly?_eq_of_rooted` applies the independent
  [rooted image relation](../../../BTree/Rooted/Image/Thms.lean).
  Even if coverage predicates differ, two certified assemblies of the
  same catalog have the same projection.
* `ofAssembly?_iff` requires a checked read and a structural
  `TableTree` on the same source, catalog roots, aligned count,
  supported header and agreement of the ordered keys and optional
  decoded fields. It proves exact recognition on that overlap without
  requiring identical offsets or cell sizes. Deriving observation
  agreement directly from the two page decoders remains open.

On arbitrary input, root labels, entry count, order and decoded shape
alone cannot certify links, page coverage, byte provenance or ownership.
No new file profile is inferred outside the overlap. Object roots,
DDL interpretation, alias and default expansion, index comparators and
host snapshot consistency remain separate obligations.

Run `lake build --wfail +Silmaril.Formats.Sqlite.Schema.Catalog.Assembly.Checks`.
The evaluated checks use the [mixed catalogs](../README.md) and the
[40-table stock file](../../../Integrity/Interior/data/README.md).
Each positive assembly passes both `WholeImage.readTree` and
`Rooted.checkImage`. The 40-table case has a leaf freeblock and
therefore lies outside `TableTree`. All fields are compared with
`SELECT rowid,* FROM sqlite_schema ORDER BY rowid`.
