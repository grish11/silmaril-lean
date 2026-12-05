# SQLELF row shapes

This API records the public row contract observed in SQLELF at commit
[`b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd`](https://github.com/fzakaria/sqlelf/tree/b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd).
The source inventory is `sqlelf/elf.py` at that revision.

`Silmaril.Elf.Sqlelf.Schema` names all twelve registered tables. `sqlSchema` preserves declaration
order and emitted storage classes. Its nullable bit records whether the generator can emit SQL
NULL, and does not claim a SQLite DDL affinity or constraint. `Relations E` contains independent
projections for all non-instruction tables. `InstructionRelation E I` keeps only the mnemonic
domain abstract. The upstream specialization is `I = String`, with operands remaining text.

Rows are lists. Duplicate rows remain observable through list membership, and no row ordering or key
constraint is promised. This leaves a later relation refinement free to choose bag inclusion or set
inclusion while preserving row presence through `RowPresent`.

SQLELF registers all twelve generators unconditionally. `cacheFlag` records the `CacheFlag` that
controls whether each generator is materialized as its ordinary table. Without that flag the same
row type is available through the virtual `raw_` alias. `backend` records whether a view depends on
LIEF, Capstone, or pyelftools. Instruction rows depend on Capstone's supported architecture and
mode. DWARF generators yield no rows when the input has no DWARF information, which is distinct
from a view that was not registered.

The API is deliberately independent of the concrete ELF parser. A later adapter can map the verified
`Silmaril.Elf.File`, LIEF, or a sub-ELF representation into these rows and can state preservation for
any function `E → E'` without changing the row declarations.

## Named table wrappers

`Silmaril.Elf.Sqlelf.Tables` also exposes one distinct Lean structure for each of the twelve
registered tables (`DynamicEntriesTable I`, `HeadersTable I`, `InstructionsTable I`,
`SectionsTable I`, `StringsTable I`, `SymbolsTable I`, `RelocationsTable I`,
`VersionRequirementsTable I`, `VersionDefinitionsTable I`, `DwarfDiesTable I`,
`DwarfDiesGraphTable I`, and `DwarfDebugLinesTable I`), together with a named equivalence
`<Name>Table.rowsEquiv I` to the matching `Rows I s` type and the schema-indexed `Table I s` /
`tableRowsEquiv I s`.

The parameter `I : Type` is uniform across all twelve wrappers: it flows through to
`InstructionRow I` in `InstructionsTable I` and is phantom for the other eleven tables. Each
wrapper stores only its upstream `rows` list, preserving row shape and duplicate multiplicity.

```lean
import Silmaril.Elf.Sqlelf.Tables

open Silmaril.Elf.Sqlelf

-- Named table structure and equivalence to the dependent `Rows` type:
#check (DynamicEntriesTable.rowsEquiv String :
  DynamicEntriesTable String ≃ Rows String .dynamicEntries)

-- Custom instruction mnemonic domain flowing through `InstructionsTable`:
#check (InstructionsTable.rowsEquiv :
  ∀ (I : Type), InstructionsTable I ≃ Rows I .instructions)

-- Schema-indexed family and generic equivalence:
#check (tableRowsEquiv String :
  ∀ (s : Schema), Table String s ≃ Rows String s)
```

## `elf_sections` from the ELF parse

[`Silmaril.Elf.Sqlelf.Sections`](../../Silmaril/Elf/Sqlelf/Sections/Defs.lean) projects the
parse `Silmaril.Elf.parse` to `elf_sections` rows (`SectionsTable String`) for an explicit path.
It has three outcomes. `invalid` means the parse rejects the bytes. `unsupported` means the file
parses but the emitter's behaviour on it is not modeled. `rows` gives one row per section, in
section-table order. An empty section table gives `rows` with no rows, which is distinct from
`invalid`. Upstream yields no rows in both cases.

The model follows SQLELF's `sections_generator` and LIEF 0.17.6. `name` is the section name, and
names that are not ASCII are unsupported. `offset` and `size` are `sh_offset` and `sh_size`.
`type` is LIEF's `Section.TYPE` member name: `SHT_NULL_` for type 0, and `RELR`, `ANDROID_REL`,
`ANDROID_RELA`, `LLVM_ADDRSIG` and `ANDROID_RELR` outside the gABI names. Types LIEF does not
name, such as `0x12345` and `SHT_GNU_LIBLIST`, are unsupported. Upstream raises `AttributeError`
on them. Processor-range types are also unsupported, because LIEF names them per machine.
`content` is the file bytes of a nonempty span that lies in the file, including for `NOBITS`.
It is empty otherwise. Headers outside `Parse.ShdrsProfile` and sizes of `2 ^ 31` bytes or more
are unsupported.

[`Thms.lean`](../../Silmaril/Elf/Sqlelf/Sections/Thms.lean) proves the following.
`ofBlob_invalid_iff` shows the outcome is `invalid` exactly when the parse rejects the bytes.
`ofFile_rows` and `ofFile_rows_length` give one row per parsed section. `ofBlob_rows_cabi`
shows nonempty rows are the strict C ABI `Elf64_Shdr` table at the certified header's
`e_shoff`, `e_shentsize` and `e_shnum`, field by field, through
[the C ABI bridge](elf-c-bridge.md). Agreement with upstream is not proved.
[`Tests.lean`](../../Silmaril/Elf/Sqlelf/Sections/Tests.lean) checks it on a 408-byte fixture
and its variants. The expected rows were produced by
`pip install git+https://github.com/fzakaria/sqlelf@b6546b0dbcbc6ff4d8f07f820ee563a0dcab6fcd`
(LIEF 0.17.6) and `sqlelf /fixture.elf --sql "select * from elf_sections"` on the same bytes:

| name | offset | size | type | content |
|---|---|---|---|---|
| (empty) | 0 | 0 | `SHT_NULL_` | empty |
| `.text` | 120 | 4 | `PROGBITS` | `909090C3` |
| `.shstrtab` | 124 | 22 | `STRTAB` | the 22 name bytes |
| `.bss` | 146 | 16 | `NOBITS` | the 16 file bytes at 146 |

The same run gives the following results. With `.bss` moved to offset 124, its content is the
`.shstrtab` bytes. With `.text` grown past the end of the file, its content is empty. Section
type `0x12345` and a `0xff` name byte make the query fail. A file with no section table yields
no rows.

```sh
lake build --wfail +Silmaril.Elf.Sqlelf.Sections.Thms +Silmaril.Elf.Sqlelf.Sections.Tests
```

## `elf_sections` as a SQLite table

[`Silmaril.Elf.Sqlelf.SectionsSql`](../../Silmaril/Elf/Sqlelf/SectionsSql/Defs.lean) feeds those
rows into the D2 SQLite catalog model ([D2](sqlite-relational-d2.md)). It is a separate module.
`Sections` and `Relations E` are unchanged and stay free of SQL values. The entry point is
`ofBlob sem path F`. It returns `invalid`, `unsupported`, `overflow`, or a `table`: a D2
`CheckedTable` over `schema`. `Outcome.snapshot?` gives a `Snapshot` holding exactly
`elf_sections` for a `table` and nothing otherwise. `ofRows` and `ofTable` do the same for any
row list or `SectionsTable I`, so another source can feed the table where it has rows. A source
without them supplies no table, rather than an empty one.

Upstream parity, from the same pinned run with its default `--cache-flag ALL`: SQLELF creates
`elf_sections` with `CREATE TABLE … AS SELECT * FROM raw_elf_sections` in the main schema.
`pragma table_info` reports `path`, `name`, `offset`, `size`, `type` and `content`, in that
order, each with no declared type, no `NOT NULL`, no default and no key. That is BLOB affinity,
so values are stored unchanged. It is a rowid table, and the rowids are `1, 2, …` in generator
order. `schema` is that declaration. The cells are UTF-8 `TEXT` for `path`, `name` and `type`, an
`INTEGER` for `offset` and `size`, and a `BLOB` of the same bytes for `content`. `decodeRow` reads
a row back from its cells.

SQLite integers are signed 64-bit, while `SectionRow.offset` and `size` are natural numbers. At
`2 ^ 63` or more the outcome is `overflow`, naming the first row and column. No value is
truncated and no row is dropped. Upstream behaves the same way: `.text` at `sh_offset = 2 ^ 63`
raises `OverflowError: int too big to convert` and creates no table, while `2 ^ 63 - 1` is
stored. A table of `2 ^ 63` rows or more would exhaust the rowids and is also `overflow`.
Upstream creates an empty table for invalid bytes. Here they give `invalid`, which is separate
from a file with no section table. That file gives a present table with zero rows.

[`Thms.lean`](../../Silmaril/Elf/Sqlelf/SectionsSql/Thms.lean) proves the schema facts above.
It also proves `ofRows_isOk_iff` and `ofRows_ok`: a table exists exactly when the values and
row count are in range, and its rows are the input rows one for one, in order, with rowids
`1, 2, …`. On the bytes side it proves `ofBlob_invalid_iff`, `ofBlob_unsupported_iff`,
`ofBlob_overflow_iff` and `snapshot?_eq_some_iff`. `ofBlob_snapshot` matches a snapshot's
rows to the parsed sections, and `ofBlob_rows_nil` covers the zero-row table.
`execute_pointRead`, `ofRows_lookup_some` and `ofRows_lookup_none` show that D3's
`CatalogExecutor.execute` runs `SELECT <column> FROM elf_sections WHERE rowid = ?1` on the
snapshot. [`Tests.lean`](../../Silmaril/Elf/Sqlelf/SectionsSql/Tests.lean) checks these on the
408-byte fixture and its variants, and the expected rowids and cells come from the upstream run.
`SELECT content FROM elf_sections WHERE rowid = 2` gives `X'909090C3'`, and rowid 5 gives no row.
The tests also cover a file with no section table, bad magic, the two `sh_offset` boundary
values and an unknown section type. The model is D2's logical snapshot. SQLite's file format,
the native engine, SQL text and agreement beyond the fixtures are out of scope.

```sh
lake build --wfail +Silmaril.Elf.Sqlelf.SectionsSql.Thms +Silmaril.Elf.Sqlelf.SectionsSql.Tests
```
