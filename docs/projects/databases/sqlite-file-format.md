# SQLite file and record readers

This slice parses SQLite database headers and page views, decodes SQLite
varints, and reads records with raw storage classes. The raw reader
distinguishes TEXT octets from BLOB octets, including malformed Unicode.
The decoded reader uses the file's declared encoding for TEXT. File
bounds, varint consumption, and selected storage-class laws are checked
in Lean. File parsing here is separate from B-tree traversal and SQL.

The Lean definitions and proofs are by Jad-Elkhaleq Ghalayini (also
credited as Jad Ghalayini), distributed under this repository's MIT
license. They follow SQLite's public-domain format documentation.
The inspected Docsrc file was `pages/fileformat2.in` at
`c6b42ef8f433261b89110e6a6229b213921b7ea791ee3b53d88c02cf773c92fd`,
SHA-256 `44f562c28dc226eeb54cb68daca5328dbf163d2c6ac901b32ff4bd88db7b0bfa`.
[SQLite file format](https://sqlite.org/fileformat2.html) ·
[SQLite copyright](https://sqlite.org/copyright.html)

```sh
make check CHECK_TARGETS=sqlite_file_format_compatibility
```

The test executable reads fresh 512-byte-page UTF-8, UTF-16LE and UTF-16BE
databases generated with the pinned Linux x86-64 SQLite 3.54.1 corpus
binary. It checks headers, signed rowids, raw bytes, interpreted records,
malformed inputs and fixture preservation. The test covers a controlled
table leaf. [Oracle provenance](../../../corpus/sqlite/package.toml)

For the broader map of SQLite formalizations (relational semantics, integrity
checking, WAL, page databases, Lemon parser, VFS, and extensions), see
[the SQLite entrypoint](sqlite.md).

## Database headers as Blob images

Import [`Silmaril.Formats.Sqlite.File.Header.Blob.Thms`](../../../Silmaril/Formats/Sqlite/File/Header/Blob/Thms.lean)
for the SQLite traits. Here `Raw` means `Silmaril.Formats.Sqlite.File.Header.Raw`.
Its only constraint is a length of **100 bytes**. `Raw.Valid` means the
repository's `File.parseHeader?` accepts those bytes. `Raw.Validated`
retains the bytes, the parsed `File.Header` and evidence of acceptance.
Both raw and validated headers have executable bytes, width 100 and an
injective `Blob.toBlob`.

### Prefix recognition

`Silmaril.Blob.SQLiteHeader s h` means **some** byte image of `s` starts
with **some** raw header image of `h`. The target needs only `Image Raw H`.
It may have no byte provider or byte interpretation. The tail can be empty
or arbitrary. There is no page count, alignment or database integrity check.

* `iff_exists` gives a matching member of the target. `iff_canon`
  specializes to its computable singleton when available.
* On a source with at most one image, `unique_raw` identifies the matching
  raw value. `iff_mem_of_match` reduces matching any other target to
  membership of that value. Distinct targets can overlap.
* With `Blob.Bytes S`, `readRaw? s` succeeds exactly when at least 100
  bytes are available. `read? s` also validates. `map_header` proves
  agreement with `File.parseHeader?`, including failure. Exact decoding by
  `Raw.decode?` or `Raw.Validated.decode?` rejects trailing data.
  `open scoped Silmaril.Blob.SQLiteHeader` enables `canon? Raw.Validated s`.
* Import [`Blob.Window.Thms`](../../../Silmaril/Formats/Sqlite/File/Header/Blob/Window/Thms.lean)
  under the same file header path for `readWindow?`. It observes only the
  first 100 relative offsets. Success certifies the same raw prefix for
  every completion. A hole there prevents the read even if some completion
  matches. Holes in the tail do not matter.

### Whole headers

`Blob.SQLiteHeaders H` specializes `Silmaril.Header.Images Raw H`. Its
law is equality of image sets in both directions. A byte image belongs to
a state exactly when it encodes a raw header belonging to that state.
Empty and overlapping sets are allowed. Every actual image has length
100. `SQLiteHeader.iff_overlap` describes prefix matching when the source
itself is such a carrier.

`Blob.SpecificSQLiteHeader H` specializes `Silmaril.Header.Specific Raw H`.
Its `raw` function returns the unique member. `slot h f` returns the bytes
of any of the 23 fields at their exact width. `value h f` reads them as
an unsigned big-endian integer. `project? h` applies the ordinary parser.
`SQLiteHeader.readBE?_of_fixed` also works for sets whose members agree
on a particular field.

The [wire layout](https://www.sqlite.org/fileformat.html#the_database_header)
stores the 65536 page size as `00 01`. The reserved-byte count at offset 20
can be nonzero. Admission checks magic, payload fractions and zero expansion
bytes at 72–91. The cache-size word is interpreted as signed. With a nonzero
largest root, incremental-vacuum words 1 and 2 at 64–67 can give the same
parsed `File.Header`. Only the retained bytes distinguish them.

### Categories

Import [`Blob.Category.Thms`](../../../Silmaril/Formats/Sqlite/File/Header/Blob/Category/Thms.lean)
separately for the Mathlib categories in `File.Header`. `SpecificObj`
bundles carriers with a canonical raw projection. `ImagesObj mode` bundles
sets. Both default to all raw headers. `ValidSpecificObj` and
`ValidImagesObj mode` restrict every member to `Raw.Valid`. Empty sets
satisfy that restriction.

* `SpecificObj.rawTerminal` and `SpecificObj.validatedTerminal` give the
  unique maps to `Raw` and `Raw.Validated` in the respective specific
  categories. They are initial in the opposite categories.
* Set morphisms are forward functions. Membership is preserved, reflected
  or equivalent according to the mode. `ImagesObj.map_prefix` gives the
  same implication or equivalence for prefix matches. The preserving
  terminal has one state containing all allowed headers. The reflecting
  terminal has one state containing none. The exact terminal has one
  state per subset of allowed raw headers. Reflection by itself gives
  no initiality for an inhabited carrier, since there is no function
  from it to the empty carrier.
* Each `validIso` identifies the valid category with the corresponding
  full subcategory. `valid_toImages` and `SpecificObj.valid_toRaw` show
  that the validity inclusions commute with forgetting the evaluator and
  projecting to the original bytes.

[Header examples](../../../Silmaril/Formats/Sqlite/File/Header/Blob/Checks.lean)
and [category examples](../../../Silmaril/Formats/Sqlite/File/Header/Blob/Category/Checks.lean)
can be checked with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.File.Header.Blob.Checks \
  +Silmaril.Formats.Sqlite.File.Header.Blob.Category.Checks
```
