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
to use `Silmaril.Blob.SQLiteHeader s h`. It means that **some** byte image of
`s` starts with the 100 bytes of `h : File.Header.Raw.Validated`. The tail
can be empty or arbitrary. This says nothing about page alignment, page
counts, or integrity of the rest of the database.

* `File.Header.Raw` keeps any 100 bytes. `Raw.Validated` also carries the
  interpreted `File.Header` and evidence that `File.parseHeader?` accepted
  those bytes. Both have `Blob.Bytes` and `Blob.Sized` instances.
  `canonImage` specifies the unique exact image, and `toBlob_inj` says it
  determines the header value.
* `Raw.Validated.decode?` requires exactly 100 bytes. For a `Blob.Bytes`
  provider, `Blob.SQLiteHeader.read? s` reads just the prefix.
  `iff_read?` connects success to the class. `map_header` gives agreement
  with `File.parseHeader?` on all inputs, including failures.
* For a `BlobLike` source, `iff_isPrefix` identifies the class with
  `Blob.IsPrefix h s`. `unique` needs only `Blob.IsAtom s`. A source with
  several images may admit different headers. A source with no images
  cannot witness a header.
* `open scoped Silmaril.Blob.SQLiteHeader` enables the header-valued
  interpretation `IsImage s h` and, for concrete byte providers,
  `canon? Raw.Validated s`. A successful match on an atomic source
  gives `Silmaril.CanonImage s h` via `SQLiteHeader.canonImage`.

The [wire layout](https://www.sqlite.org/fileformat.html#the_database_header)
uses big-endian integers. At offset 16, `00 01` means a page size of
65536. The reserved-byte count at offset 20 can be nonzero. The reader
checks the magic, payload fractions and zero expansion bytes at 72–91.
The word at 64–67 is projected to a Boolean. With a nonzero largest root,
words 1 and 2 can give the very same `File.Header`. This is why the
byte instances use the retained raw data and why there is no unique
original byte image assigned to the interpreted fields alone.

[Kernel-checked examples](../../../Silmaril/Formats/Sqlite/File/Header/Blob/Checks.lean)
include this collision, the packed UTF-8 writer's header and arbitrary tails.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.File.Header.Blob.Checks
```
