# Byte contents and partial memory images

Import the adapter for the carrier in use. The base image API, executable
readers and SQLite ELF fixture remain independent. Names below are relative
to `Silmaril`.

## Finite contents

`Blob.toBlob x` denotes the unique erased byte string. `Blob.bytes x`
explicitly exports a concrete buffer and may allocate the entire contents.
Use `Blob.byteLength x` and a local reader for large inputs. `Bytes.spec`
certifies the singleton, `Blob.bytes_size` connects the size providers, and
`Blob.readBoth_segment_iff` connects checked extraction to the read relation.

| Import | Interpretation |
| --- | --- |
| [Prelude.Blob.Contents.Thms](../../../Silmaril/Prelude/Blob/Contents/Thms.lean) | Raw KBytes and Array UInt8. Reuses the existing ByteArray, List and Vector instances. |
| [Prelude.Blob.Carriers.Thms](../../../Silmaril/Prelude/Blob/Carriers/Thms.lean) | Well-formed KBytes subtype, Literal, KLBytes, KWBytes, NBytes, KBytesN, TBytes, KBytesPage, SizedList, function pages, FramedKBytes, PagedBytes, FamilyTree, PageSeq, Sector and CacheLine. |
| [Prelude.Blob.Packed.Thms](../../../Silmaril/Prelude/Blob/Packed/Thms.lean) | Little-endian ByteVec, PackedBytes and byte-aligned PackedNat. For other literal widths supply a local `Blob.ByteWidth bits count` proof or use `8 * count`. |
| [Machine.HDD.Blob.Thms](../../../Silmaril/Machine/HDD/Blob/Thms.lean) | Tree covers physical capacity. File and its finite ByteAligned stream end at logical EOF. A sparse zero subtree contributes actual zeros. |
| [Machine.Page.Blob.Defs](../../../Silmaril/Machine/Page/Blob/Defs.lean) | Compressed pages in increasing address order, with an indexed window for local reads. |
| [Formats.Bytes.Blob.Defs](../../../Silmaril/Formats/Bytes/Blob/Defs.lean) and [Formats.Sqlite.File.View.Blob.Defs](../../../Silmaril/Formats/Sqlite/File/View/Blob/Defs.lean) | A compact byte string and the visible slice of a bounded view. |

Raw KBytes follows `toList` and the existing byte setoid even if a node cache
is malformed. Length sums leaf widths without unpacking payloads. With `wf`,
the cached length and `sliceSpan?` agree with the image. Validated carriers
use their indices or metadata. NBytes similarly measures the leaves. Framed
and paged strings exclude unused final-page padding. Tags and text counts
do not affect bytes. Fixed widths support composite images and `NoUninit`
for canonical carriers. ByteVec, aligned PackedNat and KBytesN also cover
every bit pattern of their width (`Pod`).

The older `BytesLike.denote` rejects malformed KBytes. `KBytes.denote_iff_blob`
states that extra condition. Custom carriers may opt into precisely their
spelling relation with `BytesLike.blobImage` and, given functionality and an
executable projection, `BytesLike.blobBytes`.

`HDD.File.segment?` checks bounds before using the existing sparse range
reader. It returns a packed rope. An empty span at EOF fits. An empty span
past EOF and any overrun fail. `segment?_blob` covers both outcomes and
`readBoth_segment` certifies local successes without evaluating a snapshot.
The clipped and zero-padded HDD operations keep their original contracts.

## Concatenation and byte order

The coercion `(x : Blob)` supplied by `BlobLike` agrees with
`Blob.toBlob x`. The following imports add laws for this interpretation.
They leave numeric arithmetic and the separate SQLite interpretation intact.

| Import | Operations |
| --- | --- |
| [Prelude.Blob.Concat.Thms](../../../Silmaril/Prelude/Blob/Concat/Thms.lean) | KBytes supports `++`, `*`, `∅` and `1`. ByteArray, Array UInt8, lists of fixed-width executable elements, List ByteArray and List Blob preserve append and empty. Vector append adds the element counts. |
| [Prelude.Blob.Carriers.Algebra](../../../Silmaril/Prelude/Blob/Carriers/Algebra.lean) | KLBytes and KWBytes use their existing append and empty operations. KBytesN append adds widths. Tagged append takes the new tag explicitly. ByteVec.join places the low bytes first. |
| [Prelude.Blob.Endian.Thms](../../../Silmaril/Prelude/Blob/Endian/Thms.lean) | UInt8, UInt16, UInt32 and UInt64 retain their little-endian defaults. `Blob.be x` reverses the bytes of one word at the same width. Add [Endian.Pattern](../../../Silmaril/Prelude/Blob/Endian/Pattern.lean) for `Pod` and pattern coverage. |
| [Machine.HDD.FileSeq.Thms](../../../Silmaril/Machine/HDD/FileSeq/Thms.lean) | `a.seq ++ b.seq` and `a.seq * b.seq` join logical files, even with different page sizes. `Tree.branch` doubles physical capacity. `t.asFile` exposes the whole tree as a file. |

Use `Blob.coe_append`, `Blob.coe_mul`, `Blob.coe_empty` and `Blob.coe_one`
to transport the corresponding operation. For collections, use
`Blob.ByAppend.mk xs` to opt into multiplication by concatenation and
`1` for the empty collection. Chunk boundaries disappear from the blob.
A list of abstract blobs has a canonical image but no executable byte
provider. Ropes associate up to byte equivalence because their shapes can
differ. The optional `Prelude.Blob.Concat.Monoid` and
`Machine.HDD.FileSeq.Monoid` imports supply Mathlib monoids for the
collection wrappers and file sequences, where structural equality suffices.
With `Prelude.Blob.Mathlib.Thms`, `Blob.toBlobHom` then packages their coercion
as a monoid homomorphism.

For example, `Blob.bytes [Blob.be (0x0102 : UInt16), Blob.be (0x0304 : UInt16)]`
contains `01 02 03 04`. For words of the same type, `Blob.bytes_be_lt`
identifies lexicographic comparison of big-endian bytes with unsigned
comparison. `Blob.coe_be_lt` gives the same law for the coerced blobs.
Little-endian 256 begins with `00` and sorts before 255.

`FileSeq` stores a list of disk descriptors. Its length sums their logical
lengths. `s.segment? span` checks the combined extent, skips preceding files,
and reads only the intersecting tree ranges. In-file zeros survive and
physical padding after each EOF is excluded. Empty reads at EOF succeed.
An overrun, even an empty read beyond EOF, returns `none`.
`FileSeq.segment?_blob` identifies this reader with dense extraction.
`wf_segment` and `len_segment` certify the returned rope and its length.
Use `s.segment?` for sparse reads. Evaluating `s.toList` or `Blob.bytes s`
expands the contents.

```sh
lake build --wfail Silmaril.Prelude.Blob.Concat.Examples Silmaril.Machine.HDD.FileSeq.Examples \
  Silmaril.Prelude.Blob.Concat.Monoid Silmaril.Machine.HDD.FileSeq.Monoid
```

## Partial address spaces

[Blob.Window](../../../Silmaril/Prelude/Blob/Window/Thms.lean) takes a natural
base and length. Address arithmetic cannot wrap. Its image contains **all**
buffers of exactly that length agreeing at every observed address in the
span. Each hole varies independently, including trailing gaps. Observations
outside the span are irrelevant. Use `whole` for a source with a declared
extent. An unbounded table has no implicit EOF. To represent all of its
mappings at once, choose a span containing their support.

A window has `DynSized` and is canonical exactly when covered. Its `read?`
checks a relative span and requires observations at every requested byte.
Success certifies `ReadBoth` for all completions. The existence proof uses
an arbitrary assignment to holes. There is no evaluator choosing one image.

- [Semantics.Page](../../../Silmaril/Semantics/Page/Blob/Thms.lean) uses
  zero-based page numbers and positive page widths. Only defined slots
  constrain bytes. This byte projection forgets the distinction between
  absent and allocated UNDEF slots. The store's allocation and fault
  semantics are unchanged. Total and UNDEF arrays retain count × width.
  Linux proc pagemap records alone contain no page payload.
- [Machine.Memory](../../../Silmaril/Machine/Memory/Blob/Thms.lean) separates
  compatible `blobWindow` completions from strict `Extension.observe`.
  The latter preserves the packed whole-span predicate, even for correlated
  choices. Nondet and frozen Uninit obey their cell laws. A deterministic
  strict read across a hole has no image. A successful read determines the
  sole completion. Preserving reads on subspans shrinks the completion set.
- [Process.Memory](../../../Silmaril/Process/Memory/Blob/Thms.lean) requires
  a valid 64-bit span and an access kind. Only permitted, backed bytes are
  visible. Region extension refines the images at the same span and access.

## SQLite ELF

The [standalone theorem](../../../tests/tools/lean-hdd/SqliteBlob.lean)
identifies `Generated.LeanHdd.SqliteS4096.file : Machine.HDD.File 12`.
`soleImage` states `Blob.CanonImage file elfBlob`, where `elfBlob` is the
image of kernel literals read independently from the complete
[SQLite 3.54.1 Linux x86-64 shared object](../hdd-sqlite.md).
`elfBlob_length` gives 1,208,128 bytes. File-only sections and trailing
zeros are included. Physical padding, load addresses, BSS and relocations
play no role. There is no reconstruction from executable segments.
Membership in a future parsed AST's image remains open.

The [runner](../../../tests/tools/lean-hdd/sqlite-blob.sh) checks the
[producer SHA-256](../../../tools/hdd-sqlite/pilot.elf.json) and generates
the 4096-byte store in a temporary directory. File I/O, the hash check and
the provenance of the input are external to Lean. The kernel checks
equality of the packed logical range with the declared KBytes via
`KBytes.beq` and its soundness theorem. No asset equality axiom or native
decision procedure is used. The runner prints the transitive axioms.

```sh
lake build --wfail +Silmaril.Machine.Memory.Blob.Examples \
  +Silmaril.Semantics.Page.Blob.Examples +Silmaril.Process.Memory.Blob.Thms
bash tools/hdd-sqlite/build.sh build/sqlite-blob-pilot
bash tests/tools/lean-hdd/sqlite-blob.sh build/sqlite-blob-pilot/libsqlite3.so
```

Use a fresh producer output directory. The standalone check requires Bash,
jq, sha256sum, Python 3.11+ and the pinned Lean environment. The producer
also requires Docker. The library build does not load the generated modules.
