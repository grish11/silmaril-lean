# Fixed flat PLAIN Parquet whole-file relation

`Silmaril.Formats.Parquet.WholeFile.valid` is a fixed profile for a flat file
with exactly two selected leaves. The INT32 leaf must occupy physical schema
position 0 and the BYTE_ARRAY leaf position 1. Both use the existing codec-0
PLAIN admission. The relation is separate from unrestricted Parquet validity.

`openFileOrdered` rejects a swapped selection. `Derivation.ordered` and
`Derivation.orderedBindings` retain the order premise in every whole-file
witness. `Derivation.readAll` records complete ordered group decoding, while
`Derivation.groupWire` retains page, chunk, and physical slot evidence outside
the abstract table observation. `derivation_of_complete_read` derives the
row-group count from `List.Forall₂.length_eq`, derives each group witness from
`List.Forall₂.get` and `readGroup_wire`, and packages a checked ordered open,
complete reader result, and per-group wire witnesses into a
`WholeFile.Derivation`. `valid_of_complete_read` returns the declarative
`valid` judgment directly from those admissions and the complete reader.

The executable controls are in
[`WholeFile.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Tests.lean).
They check every row in both positive groups, including null and empty-byte
cells, reject a genuinely reversed physical schema with correctly typed
selectors, and retain a malformed referenced payload chunk as an exact read
failure.
Independent PyArrow 26.0.1 and Thrift 0.25.0 checks are in
[`scripts/parquet-int32-byte-array-group/Check.py`](../../../scripts/parquet-int32-byte-array-group/Check.py).
They compare exact ordered tables, page counts, and the malformed referenced
chunk. The malformed control is intentionally selected, so the relation does
not claim to erase a reachable physical error.

An independently generated reversed-schema control can be produced with the
pinned PyArrow producer using
[`GenerateReversed.py`](../../../scripts/parquet-int32-byte-array-group/GenerateReversed.py).
The checked-in control is checked byte-for-byte and by SHA-256
with [`CheckReversed.py`](../../../scripts/parquet-int32-byte-array-group/CheckReversed.py).
The normative clause inventory for extending this profile is tracked in
[`parquet-normative-coverage-inventory.md`](parquet-normative-coverage-inventory.md).

## Ordered leaf lists

[`WholeFile.Ordered.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Defs.lean)
removes the fixed `[INT32, BYTE_ARRAY]` width and order. The observed schema is
the file's complete flat leaf list in footer order. Each position is an INT32 or
a BYTE_ARRAY leaf, required or optional. A `Derivation` records five things:

- The checked snapshot of exactly the source bytes.
- A flat root whose children are exactly the leaves (`coverage`: no extra or
  missing leaf).
- A binding of position `i` to footer leaf `i` (`positions`: no projection or
  reordering).
- For every footer row group, aligned columns whose row count is the group's
  footer row count. Each leaf of each group has its own source-bound
  `FlatColumn.ColumnWire` chunk and page evidence.
- The observed rows: the groups' rows in footer order.

The page profile is unchanged: uncompressed codec-0 PLAIN pages decoded by the
existing callbacks.

[`Ordered.Thms`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Thms.lean)
proves the following:

- `schema_length` and `valid_schema_length`: the footer schema is the root plus
  one leaf per position.
- `leaf_at`: each position's footer name, physical type and nullability.
- `positions_injective`.
- `toRows_cell`: row order inside a group.
- `rowCount`: the observed row count is the sum of group row counts.
- `fixed_le`: `WholeFile.valid ≤ Ordered.valid`, so the old exact profile is
  the width-two instance. `MixedV1.ordered_valid_table` transports the fixture
  theorem without re-running its kernel proof.

### Reader

[`Ordered.Reader`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Reader/Defs.lean)
is the executable checker. Its steps:

- `openFile` checks the snapshot and requires a flat root whose children are
  exactly the leaves.
- It binds footer leaf `i` by its own name, kind and nullability, and requires
  the binding to resolve to ordinal `i`. A leaf of any other physical type or
  repetition is rejected (`unsupportedLeaf`), not skipped.
- `readGroup` reads every leaf chunk of a footer group with the existing PLAIN
  callbacks and checks each column against the footer row count.
- `readFile` reads every footer group in order.

`readFile_valid` proves that a successful read is admitted by
`Ordered.valid`. `readGroup_wire` exposes the per-leaf chunk evidence; each
`FlatColumn.readColumn` result is turned into a `ColumnWire` in the same footer
group.

[`Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Reader/Tests.lean)
contains the executable controls:

- The four-leaf interleaved `ordered-four-v1.parquet`: BYTE_ARRAY optional,
  INT32 required, BYTE_ARRAY required, INT32 optional. It has two row groups of
  3 and 2 rows. The test asserts the exact ordered schema and every row.
- The BYTE_ARRAY-first `reversed-plain-v1.parquet`: exact schema and rows.
- `mixed-v1.parquet`.
- Rejection of `ordered-int64-extra-v1.parquet` at its INT64 leaf.

The fixtures are generated by
[`Generate.py`](../../../scripts/parquet-ordered-leaves/Generate.py) with PyArrow
26.0.1. They are byte-reproducible, and
[`Check.py`](../../../scripts/parquet-ordered-leaves/Check.py) independently checks
their SHA-256, ordered physical schema, row groups, codec, encodings and rows.

### Kernel-checked four-leaf fixture

[`Ordered.Four.valid_expected`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Four/Thms.lean)
proves that the exact `ordered-four-v1.parquet` bytes have an admitted
observation whose ordered schema and row-major cells are exactly `expected`.
`expected` lists `label`, `count`, `note` and `delta`, with their kinds and
nullability, and all five rows. `valid_shape` restates width 4 and 5 rows. The
[proof](../../../Silmaril/Proofs/Formats/Parquet/WholeFile/Ordered/Four.lean)
runs the unmodified ordered reader with `decide +kernel` and concludes through
`readFile_valid`. That makes it the reader's soundness theorem applied to the
fixture, not a guard.

The footer check's sibling-name `HashSet` is rewritten to the list reference
[`Footer.ListNames`](../../../Silmaril/Formats/Parquet/Footer/Validation/ListNames/Thms.lean).
`schemaLeavesWith_eq` proves that reference equal to the check for every
input. The module takes about 2 minutes of kernel time.

## Per-chunk codecs

[`WholeFile.Ordered.Codec.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Defs.lean)
extends the ordered relation. It leaves `Ordered.valid` and its reader
unchanged. For every footer row group and every leaf, the chunk is read under
the codec its own footer metadata declares: 0 (uncompressed) or 1 (raw Snappy).
So different leaves, and different groups, may mix codecs. The chunk evidence
is `FlatColumn.ColumnWireWith codec` together with `CheckedCallbackWire`. That
records `metadata.codec`, the exact chunk span and frames, each page's checksum
status, and the callback result on the exact framed body.

No Snappy decoder is duplicated:

- INT32 Snappy pages use the existing `FlatScan.Snappy.decodePage`.
- BYTE_ARRAY pages use the existing PLAIN callback, which passes the footer
  codec to `ScalarPage`.

`Codec.unsupported_codec_excluded` is the relation-level exclusion. For any
derivation, not only the reader's, every footer chunk of every observed leaf in
every footer group declares codec 0 or 1 (`derivation_codec`). So a chunk
declaring GZIP or any other codec at such a group and leaf rules out the
derivation. The GZIP fixture `#guard` tests only the reader's behaviour.

`Codec.ordered_le` and `Codec.fixed_le` show that the uncompressed ordered
relation and the fixed two-leaf profile are its codec-0 instances.

The [reader](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Reader/Defs.lean)
reuses `Ordered.openFile`. For each chunk it looks up the footer codec, rejects
any id other than 0 or 1 (`unsupportedCodec`), and reads the chunk with
`FlatColumn.readColumnFor` under that codec. `readColumnFor` checks the codec
again and verifies Snappy page checksums. `readFile_valid` proves the reader
sound, via the existing `FlatColumn.readColumnFor_checked_wire`.

[`Codec.Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Reader/Tests.lean)
checks four things:

- The exact ordered schema and rows of `mixed-codecs-v1.parquet`: Snappy
  `label`, uncompressed `count`, Snappy `note`, Snappy `delta`, in two row
  groups.
- Each chunk's footer codec.
- That the uncompressed reader rejects the Snappy chunk.
- Rejection of a GZIP chunk with its footer codec id. The all-uncompressed
  fixture reads identically under both readers.

The fixtures are generated by
[`Generate.py`](../../../scripts/parquet-ordered-codecs/Generate.py) with PyArrow
26.0.1, byte-reproducibly. [`Check.py`](../../../scripts/parquet-ordered-codecs/Check.py)
independently checks their SHA-256, schema, per-chunk codecs, encodings and
rows.

[`Codec.Mixed.valid_expected`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Mixed/Thms.lean)
proves that the exact pinned `mixed-codecs-v1.parquet` bytes have an observation
admitted by `Codec.valid` whose ordered schema and all five rows are exactly
`expected`. `valid_shape` restates width 4 and 5 rows. The
[proof](../../../Silmaril/Proofs/Formats/Parquet/WholeFile/Ordered/Codec/Mixed.lean)
works like `Ordered.Four`: it rewrites the footer check to the universally
equal `Footer.ListNames` reference with the source abstracted, then runs the
unmodified codec reader with `decide +kernel`, including raw Snappy
decompression of the `label`, `note` and `delta` chunks. It concludes through
`readFile_valid`.

The one Snappy-specific blocker was `Array.appendList`, used by literal
expansion. Its body is not exposed by the core module `Init.Data.Array.Basic`,
so the proof module imports it with `import all`. No decoder is changed or
duplicated. The module takes about 2 minutes of kernel time.

## Per-chunk ZSTD

[`WholeFile.Ordered.Zstd.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Zstd/Defs.lean)
is a new point. It admits, per chunk, codec 0, 1 or 6 (ZSTD) for both INT32 and
BYTE_ARRAY leaves. `Ordered.Codec.valid` stays unchanged as the 0/1-only policy.
`ChunkCodec.base` embeds its codecs, and `Zstd.codec_le : Codec.valid ≤
Zstd.valid` proves the inclusion. `ordered_le` and `fixed_le` follow.

ZSTD pages reuse the existing proved codec-6 support:

- INT32 pages use `FlatColumn.Zstd.decodePage`.
- BYTE_ARRAY pages compose `FlatColumn.pageParameters`,
  `FlatColumn.Zstd.prepareFor 0`, `Plain.ByteArray.decode` and
  `FlatPage.reconstruct` (`decodeByteArrayZstd`). `decodeByteArrayZstd_sound`
  exposes the `prepareFor_sound` evidence.

Chunks are bound to their footer codec, extent, frames, page checksum status
and callback result by `FlatColumn.ColumnWireWith`. `derivation_codec` and
`unsupported_codec_excluded` restrict any derivation to codecs 0, 1 and 6.

The [reader](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Zstd/Reader/Defs.lean)
dispatches on each chunk's footer codec through `readColumnFor`.
`readFile_valid` proves it sound.

The executable controls in
[`Zstd.Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Zstd/Reader/Tests.lean)
cover:

- the exact ordered schema and rows of `mixed-zstd-v1.parquet`: ZSTD `label`,
  ZSTD `count`, Snappy `note`, uncompressed `delta`, in two row groups;
- each chunk's codec;
- rejection by the 0/1 reader;
- GZIP rejection;
- agreement with the 0/1 reader on the Snappy fixture.

The fixture is generated by
[`Generate.py`](../../../scripts/parquet-ordered-zstd/Generate.py) with PyArrow
26.0.1, byte-reproducibly. [`Check.py`](../../../scripts/parquet-ordered-zstd/Check.py)
independently checks it.

GZIP was not chosen. `FlatColumn.CodecProfile` has no GZIP case, so
`readColumnFor` cannot admit codec-2 chunks. The only GZIP chunk walk
(`ByteArrayFallback.readBoundGroupWithCodec`) takes only optional BYTE_ARRAY
bindings, and `Plain.ByteArray.File.Limits.scalar` fixes the GZIP call budget
at 0. LZ4_RAW also lacks a `CodecProfile` case.

## Per-chunk LZ4_RAW

[`WholeFile.Ordered.Lz4Raw.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Lz4Raw/Defs.lean)
is a new point. It admits, per chunk, codec 0, 1, 6 or 7 (LZ4_RAW) for both
INT32 and BYTE_ARRAY leaves. `Ordered.Zstd.valid` stays unchanged and embeds
through `ChunkCodec.base` (`Lz4Raw.zstd_le`). The earlier points follow.

LZ4_RAW chunks use the common column walk (`FlatColumn.CodecProfile.lz4Raw`)
and the common PLAIN page callback (`FlatColumn.Plain.decodePage`) for both
kinds, so no decompressor is duplicated. Every LZ4_RAW page records, besides
its callback evidence, the independently specified
[`PageBody.Holds`](parquet-page-body.md) relation for its exact framed body
under footer codec 7, and `PageBody.Fits`. `derivation_codec` and
`unsupported_codec_excluded` restrict any derivation to codecs 0, 1, 6 and 7.
`readFile_valid` proves the reader sound.

[`Lz4Raw.Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Lz4Raw/Reader/Tests.lean)
checks the exact ordered schema and rows of `mixed-lz4raw-v1.parquet` (V1 data
pages) and `mixed-lz4raw-v2.parquet` (V2). In both files `label` and `count`
are LZ4_RAW, `note` is ZSTD and `delta` is Snappy. The tests also check each
chunk's codec, rejection by the ZSTD-point reader, GZIP rejection, and
agreement on the ZSTD fixture.
[`Generate.py`](../../../scripts/parquet-ordered-lz4raw/Generate.py) produces the
files byte-reproducibly with PyArrow 26.0.1.
[`Check.py`](../../../scripts/parquet-ordered-lz4raw/Check.py) checks them
independently, reading the footer codec ids from the raw Thrift footer.

## Per-chunk GZIP

[`WholeFile.Ordered.Gzip.valid`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Gzip/Defs.lean)
is a new point. It admits, per chunk, codec 0, 1, 2 (GZIP), 6 or 7 for both
INT32 and BYTE_ARRAY leaves. `Ordered.Lz4Raw.valid` stays unchanged and embeds
through `ChunkCodec.base` (`Gzip.lz4Raw_le`, under the default GZIP call
budget). The earlier points follow.

GZIP chunks use the common column walk (`FlatColumn.CodecProfile.gzip`) and the
common PLAIN callback for both kinds. The GZIP controller-call budget is the
explicit resource limit `gzipCalls`. The payload path decodes exactly one RFC
1952 member per page (`PageBody.decode_gzip_member`).

Every GZIP page records `PageBody.Holds` for its exact framed body under
codec 2. That is the declarative `ContainerSpec.GzipFile` relation (RFC 1952
over `DeflateSpec`), with the V1/V2 level and size handling. Each page also
records `PageBody.Fits`. `derivation_codec` and `unsupported_codec_excluded`
restrict any derivation to codecs 0, 1, 2, 6 and 7. `readFile_valid` proves
the reader sound.

[`Gzip.Reader.Tests`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Gzip/Reader/Tests.lean)
covers:

- the exact ordered schema and rows of `mixed-gzip-v1.parquet` (V1 pages) and
  `mixed-gzip-v2.parquet` (V2), where `label` and `count` are GZIP, `note` is
  ZSTD and `delta` is LZ4_RAW;
- each chunk's codec;
- rejection by the LZ4_RAW-point reader;
- the earlier `gzip-leaf-v1.parquet` control now reading to its exact table;
- agreement on the LZ4_RAW fixture.

[`Generate.py`](../../../scripts/parquet-ordered-gzip/Generate.py) produces the
files byte-reproducibly with PyArrow 26.0.1.
[`Check.py`](../../../scripts/parquet-ordered-gzip/Check.py) checks them
independently, reading the codec ids from the raw Thrift footer.

## Kernel-checked fixture

[`WholeFile.MixedV1`](../../../Silmaril/Formats/Parquet/WholeFile/MixedV1/Thms.lean)
proves `valid bytes table` for the exact checked-in
`data/parquet-mixed-row-window/mixed-v1.parquet` (1796 bytes, one row group).
`table` is `observation number text [rows]`, with the ordered optional
`number` INT32 and `text` BYTE_ARRAY leaves and all twelve rows written out.
`table_kinds` and `table_cells` restate the ordered schema and every cell.
These are the same values the executable PyArrow-agreement control checks.
The theorem is a kernel proof, not a `#guard`. It adds no axiom or oracle and
does not widen the fixed two-leaf ordered PLAIN profile.

The kernel cannot reduce `String.hash`, so it cannot evaluate the footer schema
check's sibling-name `Std.HashSet`. The
[proof](../../../Silmaril/Proofs/Formats/Parquet/WholeFile/MixedV1.lean) proves
`Footer.schemaLeavesWith` equal, for all inputs, to a list-based reference. It
rewrites only that function and then runs the unmodified ordered reader on the
bytes with `decide +kernel`. That rewrite happens with the source abstracted,
so the kernel reduces the concrete bytes only once. The module takes about
2.5 minutes of kernel time.

Scoped build:

```sh
lake build --wfail \
  +Silmaril.Formats.Parquet.WholeFile.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Four.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Reader.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Mixed.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Reader.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Zstd.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Lz4Raw.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip.Reader.Tests \
  +Silmaril.Formats.Parquet.WholeFile.MixedV1.Thms
```

## The two-leaf PLAIN profile over a codec collection

[`WholeFile/CodecCollection`](../../../Silmaril/Formats/Parquet/WholeFile/CodecCollection/Defs.lean)
is additive. `valid`, `OrderedFlat` and the profile readers are unchanged.

- **Result.** `valid_pagesWith`: every page of both selected column chunks, in
  every row group of a `valid` file, is a codec-0 page body under
  `PageBody.HoldsWith t`. This holds for every collection `t` whose codec-0
  relation contains the identity (`ColumnPagesWith`).
  `valid_pagesWith_table` is the default `PageBody.table` case.
- **Strength.** This is soundness (a refinement), not an equivalence. No new
  validity relation is defined.
- **Obstacles to threading `t` into the relation itself.**
  - The profile is codec-0 only: `FlatColumn.ColumnWire` is
    `ColumnWireFor .uncompressed`.
  - Its page premises are reader-callback successes (`CallbackWire`), which
    expand the body and decode PLAIN values and levels in one step, with no
    declarative value relation to pair with `HoldsWith`.
  - `Derivation` is stated by reader success.

  Threading `t` would need a declarative page relation in the shared
  `FlatColumn` module, or a copy of the model.
- **Routing the reader.** Routing the existing reader through
  `PageBody.bodyWith` would change the INT32 and BYTE_ARRAY page callbacks,
  which interleave expansion with value decoding, so it is not done here.

### Expanded PLAIN INT32 pages (prerequisite)

[`FlatColumn/Expanded`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Defs.lean)
is the declarative page relation that the codec-collection bridge above lacked,
starting with one shape: flat REQUIRED V2 PLAIN INT32.

- **The relation.** `RequiredV2Int32 counts levels values slots` relates an
  already expanded page to its slots, with no reader in the relation. It keeps
  level counts, input sizes and value arity apart. The value region is
  `PlainInt32`: one 4-byte little-endian two's-complement word per value.
- **Laws.**
  - `plainInt32_iff_decode`: the existing PLAIN decoder agrees with the
    relation.
  - `check_iff`: the small post-expansion checker `checkRequiredV2Int32` is
    exact for the relation.
  - `values_length` and `required_unique`.
- **Not covered.** Optional columns, which need definition levels from
  `Hybrid.Wire`, are not covered yet.

#### Over a codec collection

[`FlatColumn/Expanded/Collection`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Collection/Defs.lean)
composes the codec framing (`PageBody.HoldsWith t`) with the expanded page
meaning (`RequiredV2Int32`).

- **Relation.** `RequiredV2PageWith t` contains no reader.
- **Readable form.** `readRequiredV2 C` runs `bodyWith C` and then the exact
  checker. `readRequiredV2_sound` proves its successes satisfy the relation.
- **Extents.** `extents`: the stored body has the declared compressed size, the
  declared uncompressed size is `4 · numValues`, and there are `numValues`
  slots.
- **Completeness.** Not claimed, because `Checked` has none.
- **Example.** `Collection/Examples` reads a GZIP (fixed-Huffman) page through
  the default `payload` in the kernel.

#### One column chunk

[`FlatColumn/Expanded/Chunk`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Defs.lean)
lifts the required V2 page relation to the framed pages of one column chunk.

- **Page metadata.** `pageMeta` projects sizes, V2 counts and `is_compressed`
  from each frame's header, for V2 PLAIN data pages only. Every other page kind
  or encoding is rejected, not filtered.
- **Relation.** `RequiredV2ChunkWith t` is `Page.Chain` framing inside the
  source, plus `Forall₂` of `RequiredV2PageWith t` over the frames' exact
  payloads, with the concatenated slots numbering the admitted rows.
- **Reader.** `readRequiredV2Chunk C` is the checked reader.
- **Laws.** `readRequiredV2Chunk_sound`, and `slots_counts`: the slots equal the
  admitted rows and the sum of the pages' declared values, and every page has
  `rows = numValues` and no nulls.
- **Fixture.** `Chunk/Examples` checks in the kernel a real 3-page PyArrow chunk
  (`data/parquet-required-v2-int32`, generated by
  `scripts/parquet-required-v2-int32/generate.py`) and rejects a wrong row count.

#### One required column selected by the footer

[`RequiredChunk.SelectedChunk`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Selected/Defs.lean)
associates the sole flat REQUIRED INT32 leaf and row group of a checked
snapshot with a `RequiredChunk.ChunkBytes` witness. The column declares PLAIN
and has no dictionary or index page offset. Its codec and byte span and the
group's row count select the witness on the snapshot's own bytes.

The [laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Selected/Thms.lean)
give the exact chunk extent, the column name and ordinal, and one present
INT32 per row. The row count agrees with the signed file, group and column
counts. For a matching codec profile, `columnWire` derives the existing
`ColumnWireWith` contract with `FramePage` evidence.

With the default codec table, [`ChunkBytes.unique_uncompressed`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Thms.lean)
proves uniqueness of the ordered slots when every serialized V2 PLAIN header
sets `is_compressed = false`. The frames are unique, the required pages have
no level bytes, and codec 0 leaves the stored values unchanged.
`SelectedChunk.unique_uncompressed` applies this result to two observations
under the same binding, since the footer fixes the group, column and span.

The [fixture proof](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Selected/Examples.lean)
checks the typed footer at `[100, 218)` and the binding of `x`. The selected
chunk at `[4, 100)` denotes the six observed values `1, -1, 2, -2, 3, -3`.
The footer declares GZIP, but each page has `is_compressed = false`.
`selected_iff` characterizes all observations of that binding, and
`rejects_swapped` rules out exchanging the first two values while keeping
the same row count.

For a GZIP column (codec 2), [`ChunkBytes.unique_gzip` and `SelectedChunk.unique_gzip`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Thms.lean)
allow any sequence of page compression flags. Each required page has an empty
level prefix. Its header selects either the identity or the
[right-unique GZIP relation](../../../Silmaril/Formats/Compression/Lossless/Codecs/Thms.lean)
for the stored body. Both determine the bytes of the PLAIN values.

A separate [153-byte synthetic file](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Examples.lean)
has a checked footer at `[84, 145)` selecting `x` at `[4, 84)`. Its first
page stores `1, -1` as a GZIP member and its second stores `2, -2` raw.
`MixedGzipExamples.selected_iff` proves this is the only ordered observation.
`rejects_reordered` rules out exchanging the two pairs while preserving the count.

#### One required GZIP column across row groups

[`RequiredChunk.GzipColumn`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Groups/Defs.lean)
pairs the checked footer's row-group list with one observation per group.
Each group's sole column selects its own span and has a `ChunkBytes` witness
on the same snapshot. The column's slots are the concatenation in footer order.
[`Footer.validate_signed_rowCounts`](../../../Silmaril/Formats/Parquet/Footer/Validation/Thms.lean)
supplies the signed sum and nonnegativity of the declared group counts.

The [list laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Groups/Thms.lean)
give uniqueness of both the group observations and the column. Their lengths
match the signed group counts in order and the signed file count.
`SelectedChunk.toGzipColumn` includes the single-group GZIP profile.

The [two-group regression](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Groups/Examples.lean)
reuses the preceding file's page bytes. Its new footer selects `[4, 52)` and
`[52, 84)` as separate chunks. Exchanging the groups' values keeps both
two-row counts and the four-row total, yet no segmentation of the swapped
column satisfies the original binding.

#### Two required GZIP columns in one row group

[`RequiredChunk.GzipPair`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Pair/Defs.lean)
uses two distinct leaf names in schema order. Each footer column selects its
own `ChunkBytes` witness on the same snapshot. The profile requires disjoint
spans and allows either physical order. Both columns contain present INT32
values from V2 PLAIN pages with independent compression flags.

The [pair laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Pair/Thms.lean)
identify the bindings at ordinals 0 and 1 and the corresponding footer paths.
Row `i` pairs value `i` of both columns. Projecting the rows recovers both
full columns, and the row count matches the signed group and file counts.
The bindings determine both columns and the paired rows uniquely.

A separate [185-byte regression](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Pair/Examples.lean)
reuses the two chunks above via `ChunkBytes.of_prefix_eq`. Its new footer
selects `x` at `[4, 52)` and `y` at `[52, 84)`. The only rows are
`(1, 2)` and `(-1, -2)`. Swapping the column values under these names
or reversing only `y` preserves the counts but violates the binding.

#### Two required GZIP columns across row groups

[`RequiredChunk.GzipPairGroups`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Pair/Groups/Defs.lean)
fixes the two names and their schema order once. Each footer group selects
two disjoint chunks on the same snapshot via `GzipPairChunks`. It pairs
their slots within the group before concatenating the rows in footer order.

The [group laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Pair/Groups/Thms.lean)
recover both full chunk observations from the paired rows at every group
position. `row_at` identifies the two values at each file index. `unique`
fixes both the group boundaries and the ordered rows. `counts` proves
agreement with the signed group and file counts, using the same traversal
as `GzipColumn.counts`. `GzipPair.toGroups` includes the one-group profile.

A separate [324-byte regression](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Pair/Groups/Examples.lean)
copies the two pages above in reverse order for the second group. Its
only rows are `(1, 2)`, `(-1, -2)`, `(2, 1)` and `(-2, -1)`.
Exchanging only the groups’ `y` values keeps `x` and all three counts.
No segmentation of those altered rows satisfies the bindings.

#### Any positive number of required GZIP columns

[`RequiredLeaves`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Defs.lean)
and [`GzipOrdered`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Ordered/Defs.lean)
cover the entire flat schema in order. The list of distinct names must be
nonempty so a witnessed column determines the number of rows. One binding
per name fixes the schema leaf at position `i + 1` and the chunk at footer
ordinal `i` in every group. Each chunk has the matching path and its own
required V2 PLAIN INT32 byte witness. Spans within a group must be
pairwise disjoint in any physical order.

The [assembly theorem](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Ordered/Thms.lean)
constructs a unique list of row groups from these chunk witnesses and the
signed metadata conditions. `GzipOrderedGroup.cell` uses
[`Ordered.toRows_cell`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Thms.lean)
to identify each slot. `GzipOrdered.aligned` recovers the full columns
within groups and concatenates each projection in footer order. `unique`
also permits independently constructed bindings for the same names.
`counts` gives the signed lengths at each group position and for the file.

The separate [three-column regression](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Gzip/Ordered/Examples.lean)
adds the pinned file's third raw page to the two-column data prefix.
For names `x`, `y`, `z`, the only rows are `(1, 2, 3)` and
`(-1, -2, -3)`. Exchanging `y` and `z` keeps both counts but violates
the fixed schema order, even with new bindings and group boundaries.

#### Required columns with a codec per footer chunk

[`CodecOrdered`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Defs.lean)
uses the same schema and group order. The codec can vary by group and
column. Each [`CodecChunk`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Codec/Defs.lean)
requires its declared ID to match the footer and indexes the independent
byte witness by that ID. The admitted IDs are UNCOMPRESSED (0), GZIP (2)
and legacy Hadoop-framed LZ4 (5). LZ4_RAW (7) is outside this profile.

On a V2 page with `is_compressed = false`, the value suffix uses
identity. Otherwise the declared codec applies.
[`ChunkCodec.lawful`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Codec/Thms.lean)
supplies the default-table uniqueness law for both flags.
The [ordered laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Thms.lean)
prove that independently supplied assignments agree at every footer
position and determine the same full ordered rows and boundaries.
The GZIP profile specializes this assembly and its signed count laws
to a constant assignment.

The [mixed-codec regression](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Examples.lean)
changes one footer byte in a copy of the 185-byte two-column file.
`x` still declares GZIP and `y` now declares UNCOMPRESSED.
`ChunkBytes.change_codec_of_raw` transports the raw page's byte evidence
across codec IDs. The checked footer rules out every other assignment to
`y`, including GZIP, even with arbitrary rows and bindings.

These profiles use the existing footer parser and validator. The laws
require independent chunk witnesses and give no general decoder or
whole-file completeness result.

### Expanded optional PLAIN INT32 pages

[`FlatColumn/Expanded/Optional`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Defs.lean)
covers the flat OPTIONAL V2 shape. `OptionalV2Int32` relates the expanded page
to its slots, with no reader.

- **Level counts.** No repetition bytes, `rows = numValues`, and
  `numValues < 2^31`.
- **Definition levels.** A definition section of exactly `definitionBytes`
  bytes forms a `Hybrid.Wire 1 numValues` stream of levels at most 1.
- **Nulls and values.** `nulls` is the number of level-0 slots. The PLAIN
  region holds one value per level-1 slot and is consumed exactly.
- **Assembly.** `Assemble` fills the slots.
- **Laws.**
  - `checkOptional_iff`: the checker `checkOptionalV2Int32` is exact.
  - `optional_counts`: `numValues` slots, `nulls` absent slots, and
    `4 · (numValues − nulls)` PLAIN bytes.
  - `optional_unique`.
- **Fixture.** A kernel-checked mixed-null page, plus rejections of a wrong null
  count and of a trailing PLAIN byte.
- **Not covered.** Repetition and nesting, and chunk or file lifts.

#### Optional pages over a codec collection

[`FlatColumn/Expanded/Optional/Collection`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Collection/Defs.lean)
composes the codec framing (`PageBody.HoldsWith t`) with `OptionalV2Int32`.

- **Relation.** `OptionalV2PageWith t` contains no reader. The level prefix
  stays raw, and only the value suffix is a codec slice of `t`.
- **Readable form.** `readOptionalV2 C` runs `bodyWith C` and then the exact
  optional checker. `readOptionalV2_sound` proves its successes satisfy the
  relation.
- **Extents.** `optional_extents`: a raw prefix of `definitionBytes` bytes, a
  suffix of `compressed − definitionBytes` bytes,
  `uncompressed = definitionBytes + 4 · (numValues − nulls)`, `numValues` slots
  and `nulls` absent ones.
- **Example.** `Optional/Collection/Examples` reads, in the kernel, a GZIP page
  with mixed nulls through the default `payload`, and rejects a wrong declared
  expanded size.

#### Completeness of the optional page reader

[`PageBody/Collection/Complete`](../../../Silmaril/Formats/Parquet/PageBody/Collection/Complete/Defs.lean)
states completeness as a separate caller contract.

- **Contract.** `Checked.CompleteOn C admit`: every admitted `SliceWith t` pair
  is accepted.
- **Admission.** `BodyAdmits` names the one slice `bodyWith` decodes. For V2
  that is the suffix after the raw prefix, under `v2Codec`, which is
  UNCOMPRESSED when `is_compressed` is false.
- **Body completeness.** `bodyWith_complete` holds with no premise of reader
  success.
- **Default decoder.** `payload_completeOn`: `payload` is complete for
  UNCOMPRESSED and LZ4_RAW within its byte caps.
- **Optional page.** [`Optional/Collection/Complete`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Collection/Complete/Thms.lean)
  gives `readOptionalV2_complete` and the exact `readOptionalV2_iff`, plus
  `readOptionalV2_payload_iff` for pages within their limits with a codec-0 or
  codec-7 suffix. Its example derives the default reader's result for an
  `is_compressed = false` page in a GZIP column from the relation alone.
- **Not claimed.** Completeness for compressed GZIP, Snappy, ZSTD and legacy
  LZ4 suffixes.

#### Optional column chunks

[`Optional/Chunk`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Defs.lean)
lifts `OptionalV2PageWith` to one column chunk.

- **Relation.** `ChunkPages t … frames …` is stated for given frames, because
  the page layer has no declarative header-bytes relation. It requires
  `Page.Chain` framing in the source, pages related in order through their
  projected V2 PLAIN metadata, and the concatenated nullable slots numbering the
  admitted rows.
- **Laws.**
  - `read_sound` ties the relation to the frames `Page.readChunk` produced.
  - `read_complete`: given that framing outcome, a slice-decoder completeness
    contract and page admissions, every related chunk is read.
  - `chunk_counts`: rows = Σ values, absent slots = Σ nulls.
- **Example.** A kernel-only two-page example at the relation level.

#### Declarative V2 page header bytes

[`Page/Header/Wire`](../../../Silmaril/Formats/Parquet/Page/Header/Wire/Defs.lean)
relates serialized header bytes to a typed `Page.Header`. It does not use the
header reader, `Page.readChunk` or parser success.

- **Relation.** `HeaderV2Wire limits bytes header` holds when `bytes` is one
  Compact `PageHeader` struct (`FieldsWire`) within the traversal limits.
  Its fields must project to a data page V2 header under the checked
  projection's rules:
  - type code 3;
  - nonnegative `i32` sizes and counts;
  - optional `crc`;
  - only detail field 8 present;
  - `num_nulls, num_rows ≤ num_values`;
  - level bytes within both sizes;
  - equal sizes when uncompressed;
  - `is_compressed` defaulting to true.

  Unknown field IDs, such as `statistics`, are ignored as the reader skips them.
  Duplicated or mistyped fields are outside the relation.
- **Laws.**
  - `readHeaderPrefix_wire`: on `bytes ++ rest`, the checked reader returns
    `header` and consumes exactly `bytes`.
  - `HeaderV2Wire.unique`: a window starts with at most one related header.
- **Example.** The first page header of the required V2 GZIP fixture: 24
  actual bytes, including an empty `statistics` struct. It is related by
  construction, read back through the theorem and cross-checked by kernel
  evaluation.
- **Converse** ([`Converse/Thms`](../../../Silmaril/Formats/Parquet/Page/Header/Wire/Converse/Thms.lean)).
  - `readHeaderPrefix_converse`: when the reader returns a V2 header, and the
    window reaches no unsupported Compact field type
    (`ThriftCompact.Wire.ReachesUnsupported`), the consumed prefix is in
    `HeaderV2Wire` with that header.
  - `readHeaderPrefix_supported_iff`: on accepted V2 headers, the condition is
    also necessary.
  - The example shows a header with an `i8` field inside `statistics`. The
    reader accepts it, but it reaches an unsupported type, so it is not covered.
- **Not claimed.** Accepted headers that reach unsupported field types, and
  V1, dictionary or index headers.

#### Byte-bound V2 frame chains

[`Page/Header/Wire/Chain`](../../../Silmaril/Formats/Parquet/Page/Header/Wire/Chain/Defs.lean)
binds each frame's header span to the source bytes.

- **Relation.**
  - `WireFrame limits source chunk cursor frame` combines three conditions:
    - `Page.FrameWithin` spans;
    - `HeaderV2Wire` on the exact slice `[header.start, header.stop)` of the
      source, with the frame's typed header;
    - a header no longer than `limits.maxHeaderBytes`.
  - `WireChain` chains such frames contiguously.
  - `ChunkFrames` covers the whole chunk. It adds that the chunk lies in the
    source and that the frames fit `limits.maxPages`.
- **Laws.**
  - `readPage_wire`: `Page.readPage` returns the bound frame at its cursor.
  - `readChunk_wire`: `Page.readChunk` returns exactly the bound frames, in order.
  - `ChunkFrames.unique`: the source determines the frames.
  - `WireChain.toChain`: forgetting the header bytes leaves a `Page.Chain`.
  - All of these are directional: reader success does not imply the relation.
- **Example.** The whole required V2 GZIP fixture (226 bytes, from #9977's
  generator). Three actual 24-byte headers are bound in chunk `[4, 100)`, and
  `Page.readChunk` is checked both through the theorem and by kernel evaluation.

[`Optional/Chunk/Bytes`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Bytes/Defs.lean)
lifts the optional chunk relation to bytes.

- **Relation.** `ChunkBytes … framing source chunk numRows slots` is
  `ChunkPages` over byte-bound frames, with no frames argument.
- **Laws.**
  - `read_complete_wire` and `read_complete_bytes` need a decoder completeness
    contract and page admissions. They have no premise of framing, page or
    chunk success.
  - `ChunkBytes.framed` gives the `Page.readChunk` outcome.
  - [`ChunkBytes.unique_of_lawful`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Bytes/Unique/Thms.lean)
    fixes every nullable slot in page order for a given source, span,
    framing limits and codec ID. The witnesses need no common row count
    or reader result. The header fixes the raw definition-level prefix,
    and [page uniqueness](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Collection/Thms.lean)
    uses lawfulness of the effective codec on the remaining value bytes.
  - `ChunkBytes.unique` supplies the default-table laws for UNCOMPRESSED
    (0), GZIP (2) and legacy Hadoop-framed LZ4 (5). A false V2 compression
    flag selects identity. A true or omitted flag selects the given codec.
    The chunk relation does not check a footer or determine the codec ID.
- **Example.** Two optional pages with real 21-byte Compact headers,
  `is_compressed` omitted, read through the default `payload` decoder.
  The [codec-0 witness](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Bytes/Unique/Examples.lean)
  admits only `[5, null, null, 9]`. Moving the first null before `5`
  preserves the row count, null count and ordered present values.
  `rejects_moved_null` rules out that change for any row count.
- **Scope.** `read_sound` stays at the framing level. The optional converse
  below and the [required converse](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Converse/Thms.lean)
  recover `ChunkBytes` under header admission.

#### One footer-selected optional INT32 leaf

[`OptionalChunk.SelectedChunk`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Bytes/Selected/Defs.lean)
binds the sole optional leaf in one checked row group. It shares the
[`SingleInt32Column` metadata conditions](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Selected/Defs.lean)
with the required profile. Each profile retains its own repetition
constraint and independent byte relation.

The [selection laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Bytes/Selected/Thms.lean)
identify ordinal 0, the named path and the exact span before the footer.
The footer pins the codec to UNCOMPRESSED (0), GZIP (2) or legacy
Hadoop-framed LZ4 (5). The slots are unique in page order. Their full
length, including nulls, equals the signed file and group row counts
and the column's `numValues`. The serialized page headers account for
all slots and all nulls.

A separate [126-byte codec-0 file](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Bytes/Selected/Examples.lean)
places the unchanged two-page chunk at `[4, 58)`. The checked footer
selects optional `x` and rejects a required binding. No alternative
binding or codec admits moving the first null before `5`, although
all counts and the ordered present values agree. The result is limited
to this singleton profile and gives no whole-file completeness theorem.

#### A required and an optional INT32 leaf in one group

[`MixedPair.Chunks`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Mixed/Defs.lean)
requires distinct names and binds a required leaf at column ordinal 0
and an optional leaf at ordinal 1. Both V2 PLAIN chunks have independent
byte witnesses on disjoint spans of the checked snapshot. Each footer
column pins its own codec (0, 2 or 5), independently of the page flags.
The [optional chunk laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Optional/Chunk/Bytes/Codec/Thms.lean)
also account for the nulls declared by the serialized page headers.

The [assembly laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Mixed/Thms.lean)
give a unique list of `Int32 × Option Int32` rows. Both projections
recover their entire columns, and row `i` pairs slot `i` of each.
Null slots count toward the signed file, group and column totals.

The [four-row regression](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Mixed/Examples.lean)
combines the existing GZIP and uncompressed chunks under a new footer.
Moving the first null before `5` in the second column violates the
relation while preserving the first column, all counts and the ordered
present values. This assembly covers only these two layouts in this
order and one row group.

#### Ordered required and optional INT32 leaves in one group

[`OrderedInt32.Chunks`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Defs.lean)
admits any nonempty list of distinct flat V2 PLAIN INT32 leaves in
schema order. Each ordinal selects the required or optional byte
witness according to the leaf's repetition. The footer pins the path,
codec (0, 2 or 5) and source span. Spans must be pairwise disjoint.
The profile still requires exactly one row group.

The [assembly laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Thms.lean)
use `AlignedColumns` to construct the unique ordered rows. Every
projection recovers the full column. Required cells are present, and
optional nulls count toward the signed file, group and column totals.
At least one projection is needed to determine the row count.
Independent bindings agree on names, repetitions, codecs and slots.
`Chunks.of_required` reuses existing required-only witnesses.

In the [three-column regression](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Examples.lean),
the required GZIP chunk is stored first but appears between the two
uncompressed optional leaves in schema order. Both optional columns
have a single present value, `5`. Exchanging their null positions
preserves every count and present value but violates the byte witnesses
under the fixed names.

#### Ordered groups of required and optional INT32 leaves

[`OrderedInt32.Ordered`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Groups/Defs.lean)
binds the same nonempty flat schema once for the entire footer group
list. The singleton profile shares its group-local column witnesses
with this traversal. Each group's columns may select their own lawful
codecs (0, 2 or 5). The profile requires disjoint chunk spans both
within and across groups. Cross-group separation is an explicit
assumption beyond the footer validator's individual interval checks.

The [group laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Groups/Thms.lean)
assemble unique group boundaries and rows from independent witnesses.
Each footer ordinal has one complete row list. A file projection
concatenates the corresponding group projections in footer order,
including every null. The lengths agree with the signed column, group
and file counts. `Rows.singleton` embeds the previous one-group result.
These laws apply to the admitted V2 PLAIN INT32 chunks and give no
general file completeness theorem.

The [two-group regression](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Groups/Examples.lean)
stores the two required chunks before the two optional chunks. The
optional projections are `[5, null]` and `[null, 5]`. Exchanging them
preserves all counts and each group's present values, yet no binding
or partition of the exchanged rows satisfies the same footer.

#### Successful reads at checked group and column ordinals

[`OrderedInt32.readAt`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Groups/Read/Defs.lean)
observes the existing required or optional V2 chunk reader. The binding
supplies the repetition and column ordinal. The checked group lookup
and footer supply the source span, codec and row count. The outer
option records success, discarding error details. Inner options retain
nulls.

Given an independent ordered witness, the [agreement laws](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Groups/Read/Thms.lean)
identify every successful read with its entire group projection.
Required cells are present. The framing limits must match the witness.
Scalar limits may vary. The serialized frame chain already determines
the framing result, so no additional header-window admission is needed.
The result is conditional on success for any checked decoder of the
default table and footer codecs 0, 2 or 5. The V2 flag can select a raw
suffix. For a compressed legacy LZ4 suffix, use the
[budgeted dispatch](../../../Silmaril/Formats/Parquet/PageBody/Collection/Dispatch/Thms.lean)
instead of `PageBody.payload`, which lacks that branch.

The [regression](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Groups/Read/Examples.lean)
checks all four reads of the unchanged two-group file with
`PageBody.payload` (codecs 0 and 2). General reader success remains
unproved.

#### Arrow INT32 page callback

The [Arrow event path](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Defs.lean)
uses `FlatColumn.readColumn` with `Int32ByteArrayGroup.decodeInt32`.
The column reader checks the footer codec and the binding supplies the
layout. The callback itself uses codec 0 and takes the layout as an argument.
[`V2Plain.FrameSlots`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Defs.lean)
selects the existing required or optional page relation for that layout,
header and source payload. Header serialization is established separately
by the enclosing chunk witness.

For footer codec 0 and a `FrameSlots` witness,
[`decodeInt32_iff`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Thms.lean)
characterizes callback success by `PageFits` and equality with the
witnessed slots. `decodeInt32_complete` gives the forward path from the
witness and numeric bounds to execution. `decodeInt32_eq` and
`decodeInt32_projections` recover the slots, validity mask and ordered
signed values from any successful call.

Both declared page sizes must be below `2^31` and at most
`column.maxPageBytes`. The slot count, including nulls, must be below
`Hybrid.runLimit` and at most `column.maxRows`. The witnessed definition
prefix fits within both sizes, so it meets the same byte cap. Both V2
flags select the identity codec for the suffix. The mask, PLAIN words
and null count determine the reconstructed slots. Required slots are
all present.

The [fixture checks](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Examples.lean)
derive required `[2, -2]` and optional `[5, null]` and `[null, 5]` from
the unchanged two-group file. `optionalSlotLimit` admits the last page
at six bytes and two slots. Lowering the slot cap to one gives a
`countLimit` error.

#### Column checks for one framed INT32 page

[`FrameSlots.facts`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Frame/Thms.lean)
derives equal stored and expanded sizes for codec 0, the level extents,
equal row and slot counts, and the exact null count. A required page
has no definition bytes or nulls and every slot is present.

Given this independent witness and `PageFits`, `admitPage_iff_no_crc`
proves that the column reader's PLAIN policy admits the header exactly
when it carries no CRC. With matching leaf repetition, `runPage_ok`
uses `decodeInt32_complete` to pass the output checks and return the
witnessed slots. The CRC restriction belongs to header admission.

[`requiredPage` and `secondOptionalPage`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Examples.lean)
check both steps on the original frames for `[2, -2]` and `[null, 5]`.
These results take one frame as input. The column theorem below also
handles chunk selection and the ordered traversal.

#### Arrow INT32 column read

[`V2Plain.readColumn_eq`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Column/Thms.lean)
identifies a successful `FlatColumn.readColumn` using the PLAIN policy and
the callback above with one independent
[`OrderedInt32.Column`](../../../Silmaril/Formats/Parquet/FlatColumn/Expanded/Chunk/Bytes/Ordered/Nullable/Defs.lean)
witness. The group index and bound column ordinal select the same footer
entry. The binding fixes the repetition, and the witness pins the path,
codec 0, span and row count on the same snapshot bytes.

With the same framing limits, `readChunk_wire` identifies the parsed frame
list with the serialized chain. `callbackPages_eq` applies the page law in
order and proves equality of the nested slot lists before flattening. The
[regressions](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Column/Examples.lean)
retain both boundary nulls in `[5, null] ++ [null, 9]` and read the required
second column `[2, -2]` from a mixed-codec file.

[`V2Plain.readColumnFor_complete`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Column/Thms.lean)
proves that the [reader](../../../Silmaril/Formats/Parquet/FlatColumn/Defs.lean)
returns those exact slots at the selected ordinals. The same witness
includes PLAIN (0) in the footer, excludes dictionary and index page
offsets and supplies a serialized chain within the framing budgets.
[`ColumnFits`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Column/Defs.lean)
requires only the remaining checks.

- The group fits the row limit, and both footer chunk sizes fit the chunk byte limit.
- Every footer encoding is PLAIN (0) or RLE (3).
- Each framed page has no CRC and its stored size fits the page byte limit.

The signed Compact header fields bound the stored size and slot count
below 2³¹. Codec 0 gives equal page sizes. Each page fits the row limit
because its slots are part of the witnessed column. The sum of declared
page counts and the length of the concatenated output both equal the
group row count. `optionalRowLimit` checks the two-page file at 54 chunk
bytes, six bytes per page and four rows. A three-row cap rejects the group.
This proves admission for one selected column. Source EOS and IPC writer
admission remain separate.

#### Arrow INT32 batch projection

[`ToIpc.batchInput_int32`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Thms.lean)
applies the column law to a selected position in a successful event group
read. The position indexes the checked bindings and the Arrow fields and
columns. The binding's zero-based ordinal indexes the original footer
chunk. For a successful open, [`openFile_exact`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Thms.lean)
identifies that ordinal with the request at the selected position.

`readGroup_columns` recovers the bound read and `readGroup_footer` fixes
the row count. The [typed projection](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/Thms.lean)
is total. Its field retains the source leaf's name and optionality, and
its INT32 column contains exactly the independently witnessed slots.

The [regression](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Examples.lean)
opens the unchanged two-group file with ordinals `[1, 0]` and reads
group 1. Both chunks there use codec 0. Optional `y` projects to
`[null, 5]` before required `x` with `[2, -2]`. Group 0 contains a GZIP
chunk and is outside this single-batch test.

#### Arrow INT32 event stream at EOS

[`Events.trace_indexed`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Thms.lean)
pairs the batches of a completed trace with successful group reads in
order, starting at ordinal zero.
[`ToIpc.readAll_int32`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Thms.lean)
uses the actual open and `Events.readAll` result. The checked snapshot
identifies the group indices with the complete footer list. At one
requested position, the theorem takes an independent codec-0 column
witness for each footer group. It preserves the requested leaf ordinal,
field name and nullability. There is one typed batch per group, with
exactly that group's row count and ordered nullable slots at the selected
position. The batch lists stay separate.

[`onlyYStream`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Examples.lean)
opens the same file with request `[1]`. Optional `y` appears at position
0 in two batches, `[5, null]` followed by `[null, 5]`. The unselected
GZIP chunk is never read. An open can succeed even if a later group read
fails, so the theorem requires end-of-stream. It covers typed events.

#### Collected Arrow INT32 rows

[`ToIpc.readAll_collect_int32`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Collect/Thms.lean)
projects the actual `Arrow.Events.EventStream.collect` result at the requested
position. Under the same open, EOS and independent chunk hypotheses as
`readAll_int32`, the INT32 slots equal the per-group lists concatenated
in footer order. `AlignedColumns.ofRows_toRows` recovers each batch's
column from its typed rows. Collection is total after open and forgets
batch boundaries. `readAll_int32` gives the separate boundary guarantee.

[`collectedColumn?`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Collect/Defs.lean)
returns `none` for a missing position. A present column retains its type
tag. For `some (.int32 slots)`, `slots[r]?` is `some none` for a null and
`none` for a missing row. There is no fallback cell for a different kind.
[`onlyYCollected`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Collect/Examples.lean)
gives `[5, null, null, 5]` from the unchanged request `[1]` at position 0.

#### Arrow event equivalence for a single INT32 projection

[`Events.readAll_single_int32_equivalent`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Single/Thms.lean)
applies when the request contains exactly one footer ordinal and the
actual event stream reaches EOS. The checked binding supplies the name
and nullability. The independent required or optional codec-0 V2 PLAIN
INT32 chunk witnesses supply the slot lists in footer order.
[`singleInt32Trace`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Single/Defs.lean)
turns their concatenation into one aligned batch followed by EOS.

At width one, projecting the sole cell is injective on rows.
`singleInt32_equivalent_iff` uses this fact and
[`EventStream.equivalent_open_iff`](../../../Silmaril/Formats/Arrow/Events/Thms.lean)
to characterize equivalence by the collected slots and EOS once the
field matches. `readAll_collect_int32` proves the slot equality from
the independent witnesses.

[`onlyYEquivalent`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Single/Examples.lean)
compares the unchanged two-batch read of optional `y` with one batch
containing `[5, null, null, 5]`. Event equivalence observes the schema,
ordered rows and termination. It ignores batch boundaries.

#### Arrow event equivalence for a nonempty ordered INT32 projection

[`Events.readAll_int32_equivalent`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Projection/Thms.lean)
covers any nonempty request when the file opens and the resulting group
trace reaches EOS. Every requested position needs independent codec-0
flat V2 PLAIN INT32 evidence in every footer group. Unselected leaves
need no such witnesses.

[`Int32Projection`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Projection/Defs.lean)
keeps names and required or optional layouts in request order. Each
binding selects its chunk by footer ordinal. The reference batch
concatenates each position's slots in footer group order. `Column.facts`
gives the length of each part, including nulls, so every column has the
same length as the sum of the group row counts.

`readAll_collect_int32` identifies each actual column. One position
suffices to recover the row count, which explains the nonempty request.
`AlignedColumns.ext` and `toRows_ofRows` then give equality of the full
ordered rows. The reference trace ends at EOS after one batch.

[`zyEquivalent`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Projection/Examples.lean)
requests `[2, 0]` from the unchanged three-leaf fixture. This selects
optional `z, y` and skips GZIP `x`. The rows are `(null, 5)` then
`(5, null)`. These equivalence results cover typed events only.

#### Projected INT32 group admission and source EOS

[`readGroup_int32_complete` and `readAll_int32_complete`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Projection/Thms.lean)
derive success for the same nonempty INT32 projection.
[`Int32Projection.groupBatch`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Projection/Defs.lean)
uses the footer row count and each requested position's independent
slots. The checked schema agrees with their ordered names and nullability.
`GroupFits` applies `ColumnFits` only at the selected footer ordinals
and source spans.

For one group, the snapshot lookup must identify that footer entry.
The first selected column supplies the group row limit. Each witness
gives the exact length, and `readColumnFor_complete` supplies the
successful reads required by `readGroup_columns`.

After a successful `Events.openFile`, the snapshot retains the original
group indices. If every group fits, `trace_of_indexed` gives one batch
per footer group in order followed by EOS. There is no further cursor
or batch-size check on this path. The open still checks the file byte,
field, file row and group limits, the snapshot and each requested
binding. IPC writer admission remains separate.

[`zyGroup` and `zyRead`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Projection/Examples.lean)
derive the reordered fixture's exact batch and EOS. The same proof
supplies the EOS premise of `zyEquivalent`.

#### Opening an ordered INT32 projection from a strict snapshot

[`openFile_int32_complete`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Open/Thms.lean)
derives the actual `Events.openFile` result from a successful strict
`Snapshot.check`, the selected INT32 bindings and two independent
[conditions](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Open/Defs.lean).

- `FlatSchema` gives the root arity and distinct names of childless
  physical leaves with required or optional repetition.
  `FlatSchema.of_leaves` reuses ordered INT32 leaf witnesses once the
  child counts are known. Distinct names make the first name match
  coincide with the binding's footer ordinal.
- `OpenFits` bounds file bytes, requested fields, file rows and footer
  groups. It matches the request length and each requested ordinal to
  the corresponding binding. Requests may reorder or repeat leaves.

Opening needs no page or codec evidence. For a nonempty request,
[`readAll_int32_of_snapshot`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Projection/Thms.lean)
adds the independent codec-0 column witnesses and group limits to
derive all typed batches and EOS. `zyFieldLimit` checks that a
one-field cap rejects the request `[2, 0]`.

This theorem takes strict snapshot checking as a premise.
[`Footer.readFooter_ok_iff`](../../../Silmaril/Formats/Parquet/Footer/Thms.lean)
characterizes framing and exact metadata consumption. Snapshot checking
also runs [semantic validation](../../../Silmaril/Formats/Parquet/Footer/Validation/Defs.lean)
over the entire schema, group counts and column intervals, including
unselected chunks. The opening theorem does not derive those checks
from the selected page witnesses. IPC writer admission is separate.

#### Strict snapshot admission for flat INT32 metadata

[`Footer.validate_flat_int32`](../../../Silmaril/Formats/Parquet/Footer/Validation/FlatInt32/Thms.lean)
derives successful semantic validation from
[`FlatInt32Valid`](../../../Silmaril/Formats/Parquet/Footer/Validation/FlatInt32/Defs.lean).
The profile requires version 1 or 2, a depth limit of at least two and
a nonempty flat schema of distinct required or optional INT32 leaves.
The schema walk recovers their paths and types in order. Every group's
columns match that list. Group row counts and byte sizes are nonnegative,
and the signed row counts sum to the file count.

Every column has nonnegative value and expanded byte counts. Its
positive stored extent starts at the dictionary offset when present,
otherwise at the data offset. The data and optional index page offsets
lie inside that extent. The extent and any offset index, column index
or bloom filter fit between the leading magic and the footer. For a
bloom offset without a length, the validator checks one byte.
These checks apply to unselected chunks too. They do not establish
pairwise disjointness or page decoding.

[`Snapshot.check_flat_int32`](../../../Silmaril/Formats/Parquet/Snapshot/Footer/Thms.lean)
combines validation with plaintext framing to obtain a strict snapshot
retaining the original bytes, footer span and metadata. The only reader
success premise is `Footer.readMetadataPrefix` at offset zero on the
advertised slice, under the given Compact limits and varint mode. It
must return the metadata and consume exactly `Footer.footerLength`
bytes. [`Snapshot.check_flat_int32_wire`](../../../Silmaril/Formats/Parquet/Snapshot/Footer/Wire/Thms.lean)
discharges that premise from the independent Compact wire evidence
described below.

[`zySnapshot` and `rejects_unselected_extent`](../../../Silmaril/Formats/Parquet/Snapshot/Footer/Examples.lean)
check the unchanged source of the reordered `z, y` request at depth
two. In a separate metadata copy, extending GZIP `x` to end at byte
107 crosses the footer start at 106 and yields `.pageInterval`.

#### Compact lists in file metadata

The [Compact collection laws](../../../Silmaril/Formats/ThriftCompact/Wire/Collection/Thms.lean)
cover the shared list and set header, structural traversal of a list
field and the typed list reader.
`CollectionHeaderWire` gives the element tag and either a short count
from 0 to 14 or an extended count from 15 to 2³¹ − 1. The extended
count uses an unsigned varint of at most five bytes in the reader's
canonical or permissive mode. Both forms enforce `maxCollectionSize`.

`skipList_wire` proves that the field operation in `Traversal.readStruct`
consumes exactly the list header and the witnessed payload.
`ItemsWire` joins the element encodings in order. Each `PayloadWire`
value must have the header's payload type. This covers signed integers
of width 16, 32 or 64, binary values and structs in `FieldsWire`.
Inline boolean fields are allowed inside those structs.

The enclosing struct and the list each consume one level of
`maxDepth`. The element loop uses the declared count as fuel.
`Value.Fits` checks the remaining depth, `maxStructFields` for
each struct and `maxBinaryBytes` for each binary payload.
Each struct starts with previous field ID zero and consumes its STOP.

`readList_wire` takes a uniform decoding law for one element and
independent contiguous encodings in list order. The returned cursor
advances by the header length plus the total payload length.
`CollectionHeaderWire.extent` bounds that cursor and identifies the
untouched suffix. `readList_i32_wire` discharges the element law using
signed ZigZag wire evidence.

The [unchanged footer slice](../../../Silmaril/Formats/Parquet/Footer/Metadata/Examples.lean)
of the `z, y` fixture gives the following checks. Offsets are relative
to the start of the footer at file byte 106.

| Footer list | Start | First unread byte | Verified result |
| --- | --- | --- | --- |
| Schema | 3 | 39 | Structural traversal of the root and leaves `y, x, z` |
| Row groups | 42 | 127 | Structural traversal of one row group |
| Column chunks | 44 | 121 | Structural traversal of three chunks and their nested metadata |
| Column encodings | 51, 76, 101 | 54, 79, 104 | Complete lists `[0, 3]` |

`schemaList` applies the traversal law to the four schema structs.
`schemaSpan` checks the span recorded for field 2 by the enclosing
struct reader. At depth two the reader rejects the first schema struct.

#### Indexing a struct with list fields

[`IndexedFieldsWire`](../../../Silmaril/Formats/ThriftCompact/Wire/Indexed/Defs.lean)
describes contiguous fields through STOP. Each `IndexedFieldWire` gives
the header bytes and a bounded payload. The previous ID starts at
zero and is updated at each field. A list field uses tag 9, with either
a short delta or an explicit signed ID. Its payload span includes
the collection header and every element.

[`readStruct_indexed` and `skipStruct_indexed`](../../../Silmaril/Formats/ThriftCompact/Wire/Indexed/Thms.lean)
use mutual induction over fields and struct elements. The first returns
the declared spans in wire order. The second skips the struct inside
a parent. Both end immediately after STOP. The struct takes one
level of depth and its fields must fit `maxStructFields`.

In the same footer, `yMetadataWire` describes the eight fields of
`ColumnMetaData` for `y`. `yMetadataStruct` proves both traversals
consume `[48, 69)`. The encoding and path lists occupy `[51, 54)`
and `[55, 58)`. The last field has ID 9, following ID 7. STOP at 68
belongs to the metadata, leaving the chunk's STOP at 69 unread.
`yMetadataFieldLimit` checks rejection with a seven-field budget.

The `base` rule reuses `FieldWire`. The `struct` rule starts another
indexed sequence at the payload cursor. The `structList` rule checks
the collection header against the number of elements in
`IndexedStructsWire`. Every element starts a fresh field sequence just
after the previous STOP. Lists and structs each consume one level of
depth. An empty list needs no depth for elements.

`yChunkStruct` consumes the chunk's STOP at 69. `columnChunksWire`
places the three chunks at `[45, 70)`, `[70, 95)` and `[95, 121)`.
`rowGroupStruct` consumes STOP at 126. `footerStruct` uses these
independent witnesses and the schema list to derive the four
top-level spans and final cursor 128. Seven levels suffice for
structural traversal. `footerDepthLimit` checks rejection at six.

The recursive rules cover struct fields and lists of structs with
their own list fields. Direct lists of lists, sets and maps remain
outside this grammar.

#### Typed INT32 column metadata

[`Int32ColumnFields`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Defs.lean)
ties each represented field to a unique ID, its Compact payload type
and an independent encoding occupying the entire indexed span.
An absent optional field has no matching ID. `TextWire` uses the
string's UTF-8 bytes and a bounded Compact length prefix.

[`readColumnMetadata_wire`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Thms.lean)
combines these witnesses with `readStruct_indexed`. The actual
`ColumnMetaData` reader maps physical type code 1 to INT32, reads
the encoding and path lists in order and returns the declared
metadata at the first cursor after STOP. Encoding and codec IDs
remain numeric. `readPath_wire` applies to any bounded list of
independently encoded UTF-8 strings.

[`yTypedMetadata`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Examples.lean)
checks the original record from byte 48 through STOP at 68. It has
path `["y"]`, encodings `[0, 3]` (PLAIN and RLE), codec 0, two values,
compressed and uncompressed sizes of 27 bytes and data page offset 52.
All four optional fields are absent. The chunk's STOP at 69 remains
unread. A separate path check recovers `["", "é"]` at the exact
collection and byte limits.

#### Typed column chunks in a row group

[`Int32ChunkFields`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Defs.lean)
requires a missing or empty external file path and excludes encryption
fields 8 and 9. It binds the signed file offset and nested metadata to
unique spans. Both offset-index and column-index offsets and lengths
may be present or absent. The typed callback reopens the metadata
at the start of field 3 with the reader's full depth budget.

[`readColumnChunk_wire`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Thms.lean)
combines the outer structural index with `readColumnMetadata_wire`
at that inner span. The result is the entire declared chunk record
and the cursor after its STOP. `readColumnChunks_wire` pairs the
indexed elements of a bounded struct list with the typed records
in order. Each callback starts immediately after the preceding STOP.

[`yTypedChunk` and `typedChunks`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Examples.lean)
check the original footer. The metadata and chunk STOP bytes for
`y` are at 68 and 69. The chunk reader returns at 70. The list
reader consumes `[44, 121)` and returns the original records in
order `y, x, z`, including the numeric GZIP codec ID for `x`.
No column pages are decoded.

#### Typed row groups in the INT32 footer

[`Int32GroupFields`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Defs.lean)
binds field 1 to a bounded list of local, unencrypted INT32 chunks.
It describes the total byte size and row count as signed i64 fields.
The file offset and total compressed size may each be absent or
encoded as a signed i64. Each represented field must match its
unique span when present.

[`readRowGroup_wire`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Thms.lean)
uses the structural index and the typed chunk-list law to recover
the entire row group through STOP. `readRowGroups_wire` uses the
same ordered list induction as the chunk reader. `StructListWire`
fixes the list boundaries and pairs each indexed element with its
typed fields. Neither theorem requires a successful parser call.

[`typedRowGroup` and `typedRowGroups`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Examples.lean)
recover the original group at `[43, 127)` and the singleton list
at `[42, 127)`. The group declares 84 bytes and two rows. Both
optional fields are absent. The file's STOP at 127 remains unread.

#### Typed schema elements in the flat INT32 footer

[`Int32SchemaFields`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Defs.lean)
covers two element shapes. A root has a signed i32 child count and
omits physical type and repetition. A leaf has physical type code 1
(INT32), repetition code 0 (required) or 1 (optional), and no child
count. Both shapes have a UTF-8 name and omit type length.

[`readSchemaElement_wire` and `readSchema_wire`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Thms.lean)
derive the actual typed callback results and end cursors from
independent indexed structs and field encodings. The list law
preserves element order without imposing a schema tree shape.

[`typedSchemaElements` and `typedSchema`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Examples.lean)
check each callback and the complete schema list at `[3, 39)`.

| Element | Footer span | Projected fields |
| --- | --- | --- |
| `schema` | `[4, 15)` | Three children |
| `y` | `[15, 23)` | Optional INT32 |
| `x` | `[23, 31)` | Required INT32 |
| `z` | `[31, 39)` | Optional INT32 |

#### Plaintext FileMetaData and strict snapshot admission

[`Int32MetadataWire`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Defs.lean)
binds a source cursor to one indexed struct through STOP.
`Int32FileFields` excludes encryption fields 8 and 9. It binds the
signed i32 version, ordered schema, signed i64 row count and ordered
row groups to their unique spans. The optional creator is absent or
encoded as bounded UTF-8.

[`readMetadataPrefix_wire`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Thms.lean)
derives the entire typed record and the exact cursor after STOP.
The prefix may have a suffix. For strict snapshot admission,
`check_flat_int32_wire` requires the witness to cover the advertised
footer from zero to `footerLength`, with the configured Compact
limits and varint mode. Framing and `FlatInt32Valid` supply the
separate file, schema, count and interval checks.

[`typedFileMetadata`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Examples.lean)
recovers the original version 2 record with two rows and no creator
from file bytes `[106, 234)`. The row-group list ends at footer
offset 127. The file STOP there advances the cursor to 128.
[`zySnapshot`](../../../Silmaril/Formats/Parquet/Snapshot/Footer/Examples.lean)
uses this wire witness, independently checked framing and
`footerValid` to open the strict snapshot at schema depth two.

#### From original file bytes to projected source EOS

[`readAll_int32_of_wire`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Projection/Wire/Thms.lean)
combines the strict footer proof with `readAll_int32_of_snapshot`.
The reference snapshot supplies the bytes, footer span and metadata.
Validation gives the flat schema required for binding. The proof
transfers the requested bindings and slot witnesses to the snapshot
built by the reader, which supplies its own group index.

The request must be nonempty and satisfy `OpenFits`. At every requested
position and footer group, `Int32Projection` binds required or optional
codec-0 V2 PLAIN slots to the original chunk under the framing limits.
`GroupFits` bounds rows, chunk and page sizes, restricts encoding tags
to PLAIN and RLE and excludes page CRCs. The actual `Events.readAll`
returns the ordered schema, one `groupBatch` per footer group in order
and EOS. No parser, open or read success is a premise.

[`zyRead` and `zySource`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Projection/Examples.lean)
apply the law under default limits. Request `[2, 0]` reads optional
`z` at `[79, 106)` and `y` at `[52, 79)`. The single batch has rows
`(null, 5)` and `(5, null)`. Footer validation checks GZIP `x` at
`[4, 52)`, but [group reads](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Defs.lean)
visit only the requested bindings. No decoder runs on ordinal 1.
The theorem covers typed source events. IPC writer admission remains
separate.

#### Native Arrow IPC readback of a selected INT32 column

[`ToIpc.convert_readback_int32`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Readback/Thms.lean)
applies when the checked projection opens and `ToIpc.convert` emits
bytes. Only the selected position needs an independent required or
optional codec-0 flat V2 PLAIN INT32 chunk witness in each footer group.
The source binding fixes its original leaf ordinal, name and nullability.

[`convert_readback`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/Thms.lean)
gives source EOS, native schema and stream readback, and a
[`BatchesWire`](../../../Silmaril/Formats/Arrow/MixedFlat/Timestamp/Defs.lean)
certificate through the final IPC EOS marker. `readAll_int32` identifies
the decoded field and one record batch per footer group, in order.
Each batch has the group's row count and the independently witnessed
slots at the requested position. A missing column cannot match an
INT32 column containing nulls.

[`onlyYIpc`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Readback/Examples.lean)
proves conversion and native readback under default limits for the
unchanged request `[1]`. `onlyYStream` determines both complete batches
at width one. The kernel checks writer admission for optional `y`
with `[5, null]` then `[null, 5]`. The general theorem leaves reader
and writer completeness and other selected codecs open.

#### Native Arrow IPC readback of a complete INT32 projection

[`Int32Projection.ipcStream`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Readback/Projection/Defs.lean)
uses the checked fields in request order. It builds one batch per footer
group from the group's row count and the independent slots at every
requested position. The reference retains the boundaries that event
equivalence ignores.

[`convert_readback_int32_projection`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Readback/Projection/Thms.lean)
proves that successful conversion reaches source EOS and native readback
returns this exact stream, with a schema and record certificate through
IPC EOS. The request must be nonempty. One position fixes all batch
and row counts. Applying `convert_readback_int32` at every position
and checking the batch widths gives equality of the full column lists.

At source EOS, `convert_int32_eos` reduces conversion to the checked
writer on this independent stream. The general readback theorem
requires codec-0 flat V2 PLAIN INT32 witnesses for all selected chunks
and successful conversion. It has no separate reader success premise.

#### IPC schema and stream limits for ordered INT32 projections

[`convert_int32_of_wire`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Writer/Thms.lean)
uses the file and selected page witnesses of `readAll_int32_of_wire`.
`observation_int32_batches` identifies the ordered source batches with
`p.ipcStream`. Conversion therefore runs the checked writer on the
independent stream, even when an output limit rejects it.

`emitSchema_int32` proves that the mixed writer emits the exact V5
schema frame assembled from the projected names and repetitions.
The requested width must fit the field cap. The padded schema metadata
must be smaller than $2^{31}$ bytes and fit the metadata cap. The size
includes a 48-byte Message prefix, the padded field-offset vector and
the padded field fragments, including the UTF-8 bytes of each name.
The byte tree is well formed. Its eight-byte envelope reads back with
the exact metadata length.

[`PrefixFits`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Writer/Defs.lean)
also bounds the group count, the sum of footer group row counts and
that sum times the requested width. Nulls and repeated selections
count toward the cell budget. `serialize_int32_prefix` reduces the
actual serializer to the ordered record writes. It preserves indexed
errors and places successful records between the schema frame and EOS.

#### INT32 record layout, framing and metadata readback

The [record laws](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Writer/Record/Thms.lean)
apply to each footer group in the converter's independent writer input.
`compile_int32_record` derives the slot count and required presence
from the selected byte witnesses. Optional slots may be null anywhere.
Each field contributes a node with the original row and null counts,
a validity bitmap and little-endian values, in request order.
`packed_int32_record` gives the exact buffer windows and aligned body.

For width $w$ and group row count $r$, metadata occupies $104 + 48w$
bytes. Each column contributes $\lceil r/8 \rceil$ bitmap bytes and
$4r$ value bytes, each rounded up separately to a multiple of eight.
At zero rows there are still two descriptors per field and the body
is empty. This does not extend Parquet source admission.

In addition to `PrefixFits`,
[`RecordFits`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Writer/Record/Defs.lean)
bounds the group rows and body size below $2^{63}$ and the metadata
size below $2^{31}$. All three must fit their configured IPC caps.
`checkRecord_int32`, `record_int32_admitted` and `frame_int32_record`
derive the writer checks, metadata serialization and readable frame
envelope without a writer or reader success premise. Descriptor offsets,
lengths and null counts fit the signed limits by construction.

Arrow's [`readMessage_record_of_serialize`](../../../Silmaril/Formats/Arrow/MetadataWriter/Record/Thms.lean)
proves that `readMessage` recovers the V5 record from the full slice
of the raw metadata serializer's output under the same limits.
The FlatBuffers reader recovers the row count and body length.
For $n$ nodes and $b$ buffers, it reads ordered pairs of 64-bit words
starting at bytes $96$ and $104 + 16n$, respectively. The metadata
extent $104 + 16n + 16b$ bounds both vectors and their relative offsets.

`readMessage_int32_record` applies this law with $n = w$ and $b = 2w$.
`emitRecord_int32` and `serialize_int32_records` then derive the exact
schema frame, one record frame per footer group in order and EOS from
`PrefixFits` and the per-group `RecordFits`.

#### Native INT32 record readback through EOS

The [native reader laws](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Writer/Native/Thms.lean)
apply to those same bytes, `p.ipcWire`, under the same output limits.
`readParsed_int32_record` assigns one node and two descriptors per
field. It uses the packed bitmap and signed value windows to recover
every slot, even when the reader slices the body from a larger stream.
The node checks follow from the witnessed slot lengths and required
presence. Assignment is positional, so reordering or repeating names
does not merge columns. At zero rows the descriptors select empty
windows and the batch retains its boundary.

`readRecord_int32_at` recovers a group at its aligned frame offset
and advances by the exact frame length. `readBatches_int32` starts at
$8 + \text{schemaSize}$ with the independent ordered fields. It derives
the cumulative budgets at each step, recovers the footer groups in
order and checks EOS at the end of the stream, even with no batch
fuel left.

#### From source bytes to checked IPC emission and native readback

Arrow's [`readSchema_int32`](../../../Silmaril/Formats/Arrow/MetadataWriter/Int32Schema/Thms.lean)
reads the V5 schema metadata under the field and metadata caps and the
signed metadata bound. An absent endianness slot denotes little-endian.
The offset vector starts at metadata byte 68. Its entries point to
the field tables in order. Each padded fragment contains a Boolean
nullability flag, a signed 32-bit Int type and a length-prefixed UTF-8
name followed by a zero byte. The total extent bounds every relative
offset and name length. The reader recovers the exact Lean string
without extra name restrictions. The Parquet binder still requires
distinct source leaf names and permits repeated requests.

[`readSchemaMessage_int32`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Writer/Native/Thms.lean)
applies the schema law at byte 8 of the emitted frame.
`emit_int32_complete` discharges the schema premise of
`emit_int32_of_schema`. The checked writer returns `p.ipcWire` and
native readback returns `p.ipcStream` under `PrefixFits` and
per-group `RecordFits`.

`convert_int32_complete` adds the original file framing, exact Compact
footer witness, flat schema and interval validation, nonempty ordered
request, independent column witnesses and source limits. It proves
conversion to those bytes and native readback of the specified
stream without assuming that any reader or writer succeeds.
The selected pages are codec-0 flat V2 PLAIN INT32 within the
source profile above. Unselected chunk intervals are checked without
decoding their pages.

#### Independent whole-file INT32 table

[`WholeFile.Ordered.V2Int32.File`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int32/Defs.lean)
joins the exact plaintext footer witnesses with `OrderedInt32.Ordered`.
The source schema is nonempty, with distinct names and flat required
or optional INT32 leaves. Each group covers every leaf, with disjoint
chunk spans within and between groups. The profile admits the codec
IDs 0, 2 and 5 (uncompressed, GZIP and Hadoop-framed legacy LZ4).
A witness for only the requested columns cannot establish this full
coverage. The earlier `WholeFile.Ordered.valid` uses codec-0 callback
evidence and also handles BYTE_ARRAY. Its definition is unchanged.

`File.denote` retains the full footer schema and flattens the groups
into a `Scan.Observation String WholeFile.Value`. The relation
`V2Int32.valid` is the `FormatRelation.image` of the independent files
under this map. [`valid_lawful`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int32/Thms.lean)
proves uniqueness at fixed snapshot and framing limits. The wire
witnesses give a common footer and metadata. Rebinding the leaves to
that metadata allows the ordered group uniqueness law to identify
every row, regardless of the snapshot's internal group cache.

`File.selection_ordinal` binds each `Scan.Projection` index to its
footer ordinal. For selected codec-0 chunks, `File.projection` derives
the independent slots used by `convert_int32_complete` directly from
the full groups. `File.convert_project` proves exact conversion and
native readback of the projected fields and transposed group rows.
`File.project_rows` identifies their concatenation with projection of
the denoted table. The request may repeat or reorder positions.
Conversion requires a nonempty request, `OpenFits`, `GroupFits`,
`PrefixFits` and `RecordFits`. These are sufficient conditions for
this profile. Coverage of the full Parquet standard remains open.

The [original-file proofs](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int32/Examples.lean)
identify the unique full table in `y, x, z` order. The requests
`[2, 0]` and `[2, 0, 2]` preserve the opposite null positions of
`z` and `y`. The second request copies `z` twice. Both omit GZIP
`x`, whose bytes are still witnessed in the whole-file relation.

#### Exact IPC admission for the reordered two-column fixture

[`zyIpc_iff`](../../../Silmaril/Formats/Parquet/FlatProjection/Events/ToIpc/V2Plain/Readback/Projection/Examples.lean)
characterizes conversion of the original file with default source limits
and request `[2, 0]`. The necessary and sufficient output limits are
200 metadata bytes per message, 32 body bytes, two fields, two rows per
batch, one batch, two total rows and four total cells. Each limit may
be raised independently.

`zyRead`, `observation_int32_batches` and `convert_eos` identify the actual writer input.
The [writer](../../../Silmaril/Formats/Arrow/MixedFlat/Timestamp/Writer/Defs.lean)
checks the schema, column types, lengths and nullability, signed sizes,
record metadata and padded body. It also reads the serialized stream
and compares it with its input. `zyWriter` applies `emit_int32_complete`
at every sufficient budget.
The converse uses the writer's batch
limit and the record checks recovered by `emit_wire` and `emitRecord_wire`.

The converter returns exactly `zyWire`, a 448-byte stream.

| Byte range | Contents |
| --- | --- |
| `[0, 200)` | Schema envelope and 192 metadata bytes for nullable INT32 `z, y` |
| `[200, 408)` | Record envelope and 200 metadata bytes for two nodes and four buffers |
| `[408, 440)` | Bitmap and values for each column, with validity bytes 2 then 1 |
| `[440, 448)` | IPC EOS |

`zyIpc_of_limits` proves native readback of rows `(null, 5)` then
`(5, null)` in one batch and gives a `BatchesWire` certificate starting
at byte 200. Neither writer nor reader success is assumed. `zyIpc`
specializes to default limits. These exact bytes and thresholds apply
only to this file, request and converter. GZIP `x` is never decoded.

#### Converse along frame chains and optional chunks

- **Admission.**
  - `Page.HeaderWire.WindowAdmitted limits source chunk cursor`: the exact
    parser window `fileBytes source cursor (headerWindowStop …)` reaches no
    unsupported Compact field type.
  - `FramesAdmitted` applies it at every frame's header cursor.
  - Neither mentions `ChunkFrames`, `HeaderV2Wire` or `ChunkBytes`.
- **`chunkFrames_of_readChunk`.** Suppose `Page.readChunk` returns frames, all
  V2 data pages, whose windows are admitted. Then the frames satisfy
  `ChunkFrames`. The proof reuses `readPage_exactPrefix`, `readChunk_chain` and
  `readHeaderPrefix_converse`.
- **Optional chunks** (`Optional/Chunk/Bytes/Converse`). The assumptions differ
  by direction:
  - `read_sound_bytes`: a successful read plus `HeadersAdmitted` (the windows at
    the frames `Page.readChunk` returns) gives `ChunkBytes`. No decoder contract
    is needed.
  - `read_complete_bytes` (from #10050): `ChunkBytes` plus a decoder
    `CompleteOn` contract and `PagesAdmit` gives a successful read. No window
    admission is needed.
  - `read_iff_bytes`: under all three assumptions, the reader returns the slots
    exactly when `ChunkBytes` holds.
- **Examples.**
  - The serialized two-page optional chunk: `ChunkBytes` is recovered from the
    reader's result.
  - The same chunk with an `i8` field inside a first-page `statistics` struct.
    Kernel evaluation shows both readers accept it, but `HeadersAdmitted` is
    proved false for it.
