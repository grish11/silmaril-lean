# Main file header field layouts

A field occupies `[offset, offset + size)` in bytes from the start of the file.
Every layout below is strictly sorted, has positive widths and partitions the
specified interval. Each byte has exactly one named field. No single row covers
the entire header. These statements concern the schema, independently of
whether the bytes pass validation or describe a complete file.

## SQLite database header

[SQLite §1.3](https://www.sqlite.org/fileformat.html#the_database_header)
specifies 23 rows covering `[0, 100)`. In
[`Silmaril.Formats.Sqlite.File.Header.Raw.Field`](../../../Silmaril/Formats/Sqlite/File/Header/Fields/Defs.lean),
`all` enumerates the field names and `span` uses the original `offset` and
`width` from `Field.layout`. The [reader theorem](../../../Silmaril/Formats/Sqlite/File/Header/Fields/Thms.lean)
connects each span to the value read from the wire on any observed header.
The byte at offset 20 counts reserved bytes per page. The 20 bytes at offset
72 are reserved within the header itself.

| Field | Offset | Size |
|---|---:|---:|
| `magic` | 0 | 16 |
| `pageSize` | 16 | 2 |
| `writeVersion` | 18 | 1 |
| `readVersion` | 19 | 1 |
| `reserved` | 20 | 1 |
| `maxPayload` | 21 | 1 |
| `minPayload` | 22 | 1 |
| `leafPayload` | 23 | 1 |
| `changeCounter` | 24 | 4 |
| `pageCount` | 28 | 4 |
| `freelistTrunk` | 32 | 4 |
| `freelistCount` | 36 | 4 |
| `schemaCookie` | 40 | 4 |
| `schemaFormat` | 44 | 4 |
| `cacheSize` | 48 | 4 |
| `largestRoot` | 52 | 4 |
| `encoding` | 56 | 4 |
| `userVersion` | 60 | 4 |
| `incrementalVacuum` | 64 | 4 |
| `applicationId` | 68 | 4 |
| `expansion` | 72 | 20 |
| `versionValidFor` | 92 | 4 |
| `sqliteVersion` | 96 | 4 |

## ELF main header

The [System V gABI](https://gabi.xinuos.com/elf/02-eheader.html) gives the
member order and [scalar widths](https://gabi.xinuos.com/elf/01-intro.html#data-representation).
In [`Silmaril.Elf.CAbi.Header.Field`](../../../Silmaril/Elf/CAbi/Header/Fields/Defs.lean),
`span64` uses the C ABI header constants directly. `span32` sums preceding
widths in the same order, with four-byte address and file-offset fields.
The layouts cover `[0, 52)` and `[0, 64)` in either byte order.

The ELF64 slice reader observes parts of `e_ident`. The
[reader theorems](../../../Silmaril/Elf/CAbi/Header/Fields/Thms.lean)
prove each observation lies within its named field and that observations
outside `e_ident` coincide with the entire field. The top-level list contains
one identification row including padding at offsets 9–15.

| Field | ELF32 offset | Size | ELF64 offset | Size |
|---|---:|---:|---:|---:|
| `e_ident` | 0 | 16 | 0 | 16 |
| `e_type` | 16 | 2 | 16 | 2 |
| `e_machine` | 18 | 2 | 18 | 2 |
| `e_version` | 20 | 4 | 20 | 4 |
| `e_entry` | 24 | 4 | 24 | 8 |
| `e_phoff` | 28 | 4 | 32 | 8 |
| `e_shoff` | 32 | 4 | 40 | 8 |
| `e_flags` | 36 | 4 | 48 | 4 |
| `e_ehsize` | 40 | 2 | 52 | 2 |
| `e_phentsize` | 42 | 2 | 54 | 2 |
| `e_phnum` | 44 | 2 | 56 | 2 |
| `e_shentsize` | 46 | 2 | 58 | 2 |
| `e_shnum` | 48 | 2 | 60 | 2 |
| `e_shstrndx` | 50 | 2 | 62 | 2 |

## Using the layouts

Import the respective `Header.Fields.Thms` for the field lists, proofs and
`Silmaril.OffsetSet.HasDisjointOffsets` instances. The `partition` and `owner`
theorems describe the SQLite rows. Their ELF counterparts have suffixes
`32` and `64`. Each carrier supports both `OffsetSet.Partition` and `OffsetSet.Fits`
for the stated bounds. The lists are already sorted, so the canonical layouts
retain the original wire order without sorting the fields at runtime.

The optional category modules provide the following objects.

| Module | Disjoint object | Carrier |
|---|---|---|
| [SQLite](../../../Silmaril/Formats/Sqlite/File/Header/Fields/Category/Thms.lean) | `Raw.fieldObject` | `Raw` |
| SQLite | `Raw.Validated.fieldObject` | `Raw.Validated` |
| [ELF](../../../Silmaril/Elf/CAbi/Header/Fields/Category/Thms.lean) | `fieldObject32` | `Elf32Layout`, a one-point schema |
| ELF | `fieldObject64` | `Elf64_Ehdr` |

`DisjointObj.toFinite` and `DisjointObj.toSet` give the sorted and set
objects. Passing through `FiniteObj.toSet` gives the same set object.
The theorems `fieldSetObject_mem`, `fieldSetObject32_mem` and
`fieldSetObject64_mem` characterize membership by the existence of a field
with that span. The SQLite map `Raw.Validated.forgetValidation` keeps the
layout unchanged.

Every point maps to its canonical layout by `DisjointObj.normalize`.
The generic normal forms are terminal for forward, layout-preserving
functions and initial in the opposite categories. The format objects use
those universal maps.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.File.Header.Fields.Checks +Silmaril.Elf.CAbi.Header.Fields.Checks
```

## Keeping the field names

Import `Header.Fields.Named.Thms` for [SQLite](../../../Silmaril/Formats/Sqlite/File/Header/Fields/Named/Thms.lean)
or [ELF](../../../Silmaril/Elf/CAbi/Header/Fields/Named/Thms.lean).
These optional modules give the carriers above a
[`Named.HasDisjointRows Field`](../named-offsets.md) instance.
`Field.namedRows` pairs each name in wire order with its existing span.
`namedFieldLayout` is the resulting `Named.Disjoint Field` value and
`namedFieldObject` bundles the carrier. ELF uses the suffixes `32` and `64`.
Raw and validated SQLite share the same layout.

`Named.DisjointObj.toFinite` and `Named.DisjointObj.toSet` retain the names.
`forgetLabels` recovers the corresponding plain object. At the value level,
`toDisjoint` recovers the original sorted layout. The instances reuse the
existing offset projections via `Named.HasDisjointRows.withOffsets`.

```lean
open Silmaril.OffsetSet

namespace Silmaril.Formats.Sqlite.File.Header.Raw

example (h : Raw) (f : Field) (s : Span) :
    (f, s) ∈ Named.rows h ↔ f.span = s := mem_namedFieldLayout f s

example : Named.DisjointObj.forgetLabels.obj Validated.namedFieldObject =
    Validated.fieldObject := Validated.forgetLabels_namedFieldObject

end Silmaril.Formats.Sqlite.File.Header.Raw

namespace Silmaril.Elf.CAbi.Header

example (h : namedFieldObject64.obj.carrier) :
    (Field.e_ident, Field.e_ident.span64) ∈ Named.rows h :=
  (mem_namedFieldLayout64 _ _).2 rfl

example : toDisjoint namedFieldLayout32 = fieldLayout32 := toDisjoint_namedFieldLayout32

end Silmaril.Elf.CAbi.Header
```

## Applying the layouts to ELF wire records

When `Silmaril.Elf.CAbi.Header.Wire.Defs` is available, import it alongside
`Silmaril.Elf.CAbi.Header.Fields.Thms` and use the following local instances.
The `Shaped` constructor selects the wire layout even if the identification
bytes advertise a different class. The field layout modules themselves
do not require the wire records.

```lean
open Silmaril.Elf.CAbi.Header Silmaril.OffsetSet

local instance : HasDisjointOffsets Elf32_Ehdr :=
  HasDisjointOffsets.ofFn fun _ => fieldLayout32

local instance : HasDisjointOffsets Shaped :=
  HasDisjointOffsets.ofFn fun h =>
    match h.layout with
    | .elf32 => fieldLayout32
    | .elf64 => fieldLayout64

example (h : Elf32_Ehdr) : toDisjoint (.elf32 h : Shaped) = toDisjoint h := rfl
example (h : Elf64_Ehdr) : toDisjoint (.elf64 h : Shaped) = toDisjoint h := rfl
```

With `Silmaril.Elf.CAbi.Header.Fields.Named.Thms` imported, extend those
local instances with the same choice of named fields.

```lean
local instance : Named.HasDisjointRows Field Elf32_Ehdr :=
  Named.HasDisjointRows.withOffsets (fun _ => namedFieldLayout32) fun _ =>
    erase_namedFieldLayout32

local instance : Named.HasDisjointRows Field Shaped :=
  Named.HasDisjointRows.withOffsets
    (fun h => match h.layout with
      | .elf32 => namedFieldLayout32
      | .elf64 => namedFieldLayout64)
    (fun h => by
      cases h with
      | elf32 _ => exact erase_namedFieldLayout32
      | elf64 _ => exact erase_namedFieldLayout64)

example (h : Elf32_Ehdr) : Named.rows (.elf32 h : Shaped) = Named.rows h := rfl
example (h : Elf64_Ehdr) : Named.rows (.elf64 h : Shaped) = Named.rows h := rfl
```
