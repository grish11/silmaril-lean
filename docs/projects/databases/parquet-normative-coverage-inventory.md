# Initial Parquet 2.14.0 normative coverage inventory

This initial inventory is pinned to `apache-parquet-format-2.14.0` at commit
`04d56f291ff963e98bc37ab8100e2fc133ff583c`. It records the clause families
that must be discharged before the whole-file relation can claim broader
coverage. A listed family is not admitted by this document.

| Family | Required evidence | Current state |
| --- | --- | --- |
| File envelope and footer | `PAR1`/trailer, footer length, compact-Thrift metadata, bounds, and version policy | [`WholeFile.Ordered.V2Int32.File`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int32/Defs.lean) composes plaintext framing, exact Compact footer bytes, flat INT32 validation and independent V2 PLAIN chunks at every leaf and group. [`Snapshot.check_flat_typed_wire`](../../../Silmaril/Formats/Parquet/Snapshot/Footer/Wire/Thms.lean) admits the corresponding mixed INT32/BYTE_ARRAY footer from exact Compact bytes and strict schema, count and interval invariants. |
| Schema tree | Ordered root and leaves, duplicate names, physical types, repetition, converted/logical annotations | Flat leaves are covered by existing bindings. Nested paths and logical annotations remain separate clauses. |
| Row groups and chunks | Every referenced row group and column chunk, source offsets, compressed/uncompressed sizes, and row counts | `WholeFile.Ordered` checks every footer row group and every leaf chunk, in footer order, for files whose leaves are all flat uncompressed PLAIN INT32 or BYTE_ARRAY (any number, any order). `readFile_valid` proves its reader sound. Other physical types and codecs are rejected there. [`V2Plain.File.readFile_complete`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Reader/Thms.lean) proves whole-file reader admission and exact table agreement for independent flat codec-0 V2 PLAIN witnesses under the limits and policy below. For the codec-0/raw-Snappy profile, [`Codec.V2Plain.File.accounted`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Sizes/Thms.lean) derives both header-inclusive chunk totals and actual size bounds under the independent `File.ExactSizes` restriction. [`File.layout_read`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Layout/Thms.lean) adds exact row-group totals and disjoint physical page extents under `File.LocalLayout`. |
| Page framing | Page headers, V1/V2 body sizes, dictionary pages, CRC policy, and page ordering | Existing page modules cover selected profiles. Whole-file aggregation is pending outside the fixed profile. |
| Encodings | PLAIN, dictionary, RLE/bit-packed levels, DELTA_BINARY_PACKED, DELTA_LENGTH_BYTE_ARRAY, DELTA_BYTE_ARRAY, and BYTE_STREAM_SPLIT | PLAIN and selected delta/dictionary profiles are supported independently. [V2 BYTE_STREAM_SPLIT fixed-length byte arrays](#flat-v2-byte-stream-split-fixed-length-byte-arrays) have bounded codec-0 original page and chunk readback. [Fixed-byte footer binding](#fixed-byte-footer-binding) recovers each leaf’s width at its original position. [Ordered EOS](#ordered-byte-stream-split-fixed-byte-files) preserves every fixed-byte group. A separate [fixed-byte layout certificate](#byte-stream-split-fixed-byte-file-layout) uses the width at each ordinal. [Arrow FixedSizeBinary](#arrow-fixedsizebinary-schema-and-column-buffers) includes [checked conversion](#physical-fixed-byte-parquet-to-ipc) from the independently witnessed profile to a bounded V5 stream through explicit EOS. [V2 BYTE_STREAM_SPLIT INT32](#flat-v2-byte-stream-split-int32) has bounded codec-0 signed readback through [ordered file EOS](#ordered-byte-stream-split-int32-files) and a separate [layout certificate](#byte-stream-split-int32-file-layout). [Signed INT32 IPC](#byte-stream-split-int32-to-arrow-ipc-v5) preserves every cut. [V2 BYTE_STREAM_SPLIT INT64](#flat-v2-byte-stream-split-int64) has bounded codec-0 ordered readback, a separate [layout certificate](#byte-stream-split-int64-file-layout) and [checked signed Int64 IPC](#byte-stream-split-int64-to-arrow-ipc-v5) preserving every group. [Snappy INT64](#snappy-byte-stream-split-int64-pages) has independent readback through [ordered file EOS](#ordered-snappy-byte-stream-split-int64-files) and a separate [original-frame layout certificate](#snappy-byte-stream-split-int64-file-layout). [Snappy signed Int64 IPC](#snappy-byte-stream-split-int64-to-arrow-ipc-v5) retains each original cut. [LZ4_RAW INT64](#lz4_raw-byte-stream-split-int64-pages) has independent V2 page and chunk readback through [ordered file EOS](#ordered-lz4_raw-byte-stream-split-int64-files). [Codec-7 layout](#lz4_raw-byte-stream-split-int64-file-layout) is certified separately. [LZ4_RAW signed Int64 IPC](#lz4_raw-byte-stream-split-int64-to-arrow-ipc-v5) retains every cut. [ZSTD INT64](#zstd-byte-stream-split-int64-pages) has bounded original page and chunk readback through [ordered file EOS](#ordered-zstd-byte-stream-split-int64-files). A separate [ZSTD INT64 layout certificate](#zstd-byte-stream-split-int64-file-layout) compares original frame totals and used tags. [ZSTD signed Int64 IPC](#zstd-byte-stream-split-int64-to-arrow-ipc-v5) preserves every group cut. [V2 BYTE_STREAM_SPLIT DOUBLE](#flat-v2-byte-stream-split-double) has bounded codec-0 readback of required and optional binary64 words through [ordered file EOS](#ordered-byte-stream-split-double-files), with a separate [original-frame layout certificate](#byte-stream-split-double-file-layout). The [opt-in V5 DOUBLE bridge](#ordered-double-ipc) preserves all original groups in one bounded stream through EOS. [V2 BYTE_STREAM_SPLIT FLOAT](#flat-v2-byte-stream-split-float) has bounded codec-0 readback of raw binary32 words through [ordered file EOS](#ordered-byte-stream-split-float-files) for required and optional leaves, with a separate [original-frame layout certificate](#byte-stream-split-float-file-layout). The [opt-in V5 SINGLE bridge](#ordered-float-ipc) preserves raw bits and every group through IPC EOS under explicit bounds. [Flat V2 DELTA_BYTE_ARRAY](#flat-v2-delta-byte-arrays) has independent codec-0 readback through ordered file EOS for opaque BYTE_ARRAY, with strict and explicit REQUIRED-root evidence, a separate [original-frame layout certificate](#delta-byte-array-file-layout) and [bounded V5 Binary IPC](#delta-byte-array-ipc). [Flat V2 signed delta pages](#flat-v2-signed-delta-pages) have bounded original-byte readback for INT32 and INT64, including nulls. The [INT64 file law](#ordered-flat-int64-delta-files) covers strict footer admission, ordered EOS and a separate original-frame layout check for codec 0. [Flat V2 dictionary INT32](#flat-v2-dictionary-int32) has strict footer, native group and source EOS proofs, with independent encoding coverage and header-inclusive layout checks. [PLAIN fallback](#plain-fallback-within-a-dictionary-chunk) extends these proofs to mixed page encodings within each dictionary chunk. [Per-chunk selection](#dictionary-and-dictionary-free-chunks) covers native source EOS and independent frame accounting and local separation across both modes. `BIT_PACKED` is legacy and unsupported in the current whole-file profile. [Raw Snappy dictionary chunks](#raw-snappy-dictionary-chunks) have a separate bounded INT32 scanner and [ordered snapshot source](#raw-snappy-dictionary-files) with strict footer, EOS and conditional layout theorems. [Per-chunk codecs](#per-chunk-codecs-for-flat-int32) combine these three INT32 branches in one source. [Bounded Snappy PLAIN](#bounded-snappy-plain-int32-chunks) completes the [four-branch INT32 source](#four-branch-flat-int32-source), with separate [bounded IPC admission](#four-branch-int32-ipc). Cross-product completeness is pending. |
| Compression | UNCOMPRESSED, SNAPPY, GZIP, LZ4_RAW, ZSTD, Brotli, legacy LZ4, and LZO codec IDs and framing | UNCOMPRESSED and selected modern codec readers are supported by separate profiles. LZO is explicitly unsupported here. `WholeFile.Ordered.V2Int32.valid` allows independent chunk witnesses for codecs 0, 2 and 5 (Hadoop-framed legacy LZ4). Its projected conversion theorem requires codec 0 for every selected chunk. `WholeFile.Ordered.Codec` admits whole files of flat PLAIN INT32/BYTE_ARRAY leaves whose chunks independently use UNCOMPRESSED or raw SNAPPY. Each chunk is bound to its footer codec. The reader is proved sound (`readFile_valid`). [`Codec.V2Plain.File.readFile_complete`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Thms.lean) derives admission and exact table agreement from independent flat V2 witnesses and reader bounds. `WholeFile.Ordered.Zstd` extends that point with per-chunk ZSTD for both kinds. It reuses the proved codec-6 page support, its reader is proved sound, and the UNCOMPRESSED/SNAPPY point is proved included. `WholeFile.Ordered.Lz4Raw` further adds per-chunk LZ4_RAW for both kinds through the common column walk and PLAIN callback, with each LZ4_RAW page bound to the specified page-body relation; its reader is proved sound and the ZSTD point is included. `WholeFile.Ordered.Gzip` further adds per-chunk GZIP for both kinds through the common column walk and PLAIN callback, with each GZIP page bound to the RFC 1952 page-body relation. Its reader decodes one member per page and is proved sound, and the LZ4_RAW point is included. Joins with Brotli, LZO and legacy LZ4 remain pending; those chunks are rejected. [`PageBody`](parquet-page-body.md) specifies UNCOMPRESSED, GZIP (the RFC 1952 `ContainerSpec.GzipFile`), raw SNAPPY, single-frame dictionary-free ZSTD, LZ4_RAW and legacy LZ4 (the single-chunk Hadoop-framed profile [`Lz4Hadoop.Frames`](parquet-lz4-hadoop.md), no raw fallback) V1/V2 page bodies independently of decoders. The readers are proved sound for these and exact for UNCOMPRESSED, raw SNAPPY and LZ4_RAW. Every Snappy chunk of an `Ordered.Codec` derivation and every ZSTD chunk of an `Ordered.Zstd` derivation is bound to it page by page. [Codec 7](#lz4_raw-byte-stream-split-int64-pages) has exact tag-9 INT64 page and chunk laws from raw-block evidence. Its [ordered source](#ordered-lz4_raw-byte-stream-split-int64-files) binds the original footer codec even for raw suffixes. Its [LZ4_RAW layout certificate](#lz4_raw-byte-stream-split-int64-file-layout) requires no suffix expansion. The [codec-7 IPC bridge](#lz4_raw-byte-stream-split-int64-to-arrow-ipc-v5) requires an explicit layout choice. [Codec-6 suffix admission](#zstd-byte-stream-split-int64-pages) is exact under the concrete single-frame ZSTD budgets. The separate [tag-9 INT64 file law](#ordered-zstd-byte-stream-split-int64-files) binds each chunk to the original footer and retains every group cut. [ZSTD INT64 layout](#zstd-byte-stream-split-int64-file-layout) can be checked without suffix expansion. The [ZSTD INT64 IPC bridge](#zstd-byte-stream-split-int64-to-arrow-ipc-v5) requires complete source EOS. Multi-frame, skippable-frame or dictionary ZSTD remain open; GZIP pages are bound to it in the `Ordered.Gzip` point. |
| Repetition and definition | Required, optional, repeated leaves, level cardinality, and row reconstruction, including LIST and MAP conventions | For flat codec-0 V2 PLAIN BYTE_ARRAY, [`decodeByteArray_iff` and `columnWire`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/ByteArray/Thms.lean) connect independent required or optional level and value bytes to the actual callback and the ordered column relation. [Nullable INT32 LIST](#nullable-int32-list-v2-plain-pages) has independent V2 PLAIN page readback and [bounded ordered file EOS](#nullable-int32-list-v2-plain-ordered-files) for one canonical leaf, with [typed Arrow projection and conditional IPC readback](#typed-arrow-observations-for-the-canonical-list). [Canonical INT32 MAP](#canonical-int32-map-v2-plain-sibling-chunks) has independent paired V2 PLAIN chunk readback and [ordered file EOS](#canonical-int32-map-v2-plain-ordered-files) for two canonical siblings, with [typed Arrow Map events](#typed-arrow-map-events) on unique-key rows, [agreement with independently supplied IPC streams](#independent-arrow-map-ipc-input), [canonical Map schema emission](#canonical-arrow-map-schema-emission), [physical Map body emission](#canonical-arrow-map-body-emission), [checked single-record emission](#canonical-arrow-map-record-emission), [standalone stream emission](#canonical-arrow-map-stream-emission) and [checked Parquet MAP conversion](#canonical-parquet-map-to-arrow-ipc). General ordered nested file admission remains open. |
| Logical types | DATE, TIME, TIMESTAMP, DECIMAL, UUID, JSON, BSON, interval, and modern logical-type IDs with physical constraints | Several typed profiles exist. Legacy converted annotations and modern IDs are tracked separately. They are not yet one arbitrary heterogeneous carrier. |
| Optional sections | Column indexes, offset indexes, bloom filters, encryption metadata, page checksums, and key/value metadata | Optional sections are handled only by the modules that explicitly admit them. |
| Encryption and external dependencies | Key material, AAD, external resources, and environment-indexed interpretation | Byte-only validity excludes these until an explicit environment-indexed relation is added. |
| Observation | Ordered schema, names, nullability, rows, and physical provenance | [`V2Int32.valid_lawful` and `File.convert_project`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int32/Thms.lean) prove a unique full INT32 table at fixed snapshot and framing limits and exact IPC readback of nonempty ordered projections. Selected chunks require codec 0 and the source and output bounds. [`V2Plain.valid_lawful`, `valid_ordered` and `File.project`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Thms.lean) give a unique full codec-0 mixed table at fixed snapshot and framing limits, include it in the existing ordered relation and recover each concatenated column from its rows. [`Codec.V2Plain.File.readGroups_emit` and `readFile_ipc`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Binary/Thms.lean) derive checked native IPC emission and strict readback of any positional projection from independent codec-0/raw-Snappy mixed files under the source and output bounds. |

The [independent INT32 profile](parquet-whole-file-relation.md#independent-whole-file-int32-table)
covers the full file. For BYTE_ARRAY, the [page witness](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/ByteArray/Defs.lean)
splits the codec-0 body at the declared definition length. The mask
accounts for all rows and nulls. Only present slots contribute a
four-byte little-endian length and that many opaque bytes. The
[regression](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/ByteArray/Examples.lean)
distinguishes a null from a present empty value. The latter consumes
four zero bytes. A nonempty remainder inside an otherwise admitted
body produces the PLAIN trailing-bytes error.

Both page sizes and the slot count must fit their signed 32-bit and
configured limits. Each value length must be below `2^31` and at most
`maxValueBytes`. The page cap includes the definition bytes and every
length word. With matching chunk metadata, byte-bound frames and the
group count, `columnWire` supplies the BYTE_ARRAY premise of
`WholeFile.Ordered`. It does not establish column policy admission.

The [mixed file witness](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Defs.lean)
covers every column of every group. Physical tags 1 and 6 determine the
interpretation at each path. The schema has a single root and distinct
required or optional leaves. Strict validation checks each chunk's
interval bounds and compares ordered path/type pairs. The page witnesses
add codec 0, exact slot counts and byte-bound V2 PLAIN frames. These
conditions suffice for a derivation of `WholeFile.Ordered.valid`.
The [mixed-file regression](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Examples.lean)
witnesses both pages and all 88 footer bytes. The table keeps null
and present empty bytes distinct. A wrong chunk type at the same name
and ordinal fails validation.

At fixed snapshot and page-framing limits, `V2Plain.valid_lawful`
proves that any two independent mixed witnesses for the same bytes
denote the same ordered schema and rows. Other caps may differ.
The [shared footer law](../../../Silmaril/Formats/Parquet/Footer/Wire/Thms.lean)
identifies the span and metadata without comparing snapshot caches.
Schema position determines the chunk, its frames and the slots of each
page. The result applies to the independent mixed profile. Inclusion
in `WholeFile.Ordered.valid` is one-way.

[`ByteArray.readColumnFor_complete`](../../../Silmaril/Formats/Parquet/Int32ByteArrayGroup/V2Plain/Column/Thms.lean)
shares both frame walks with INT32. Signed header widths, page counts,
null counts and required presence follow from the wire and slot witnesses.
[`File.read_columns`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Thms.lean)
derives the strict snapshot, name binding at each footer ordinal and
the exact ordered `Bound.read` result for any group at that ordinal.
The chunk must advertise PLAIN, list only PLAIN/RLE, have no dictionary
or index page offset and carry no page CRC. The group row count and both
chunk sizes must fit the configured limits. Page and value caps already
hold in the file witness. Strict interval bounds then identify the span
at the data page offset. In `mixed_read_columns` the 154-byte file
yields `[5, null]` and `[null, present empty bytes]` with a zero
value-byte cap.

[`File.ReaderFits`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Reader/Defs.lean)
adds the file-byte cap and requires the chunk and CRC conditions above
for every footer group and leaf. Under these conditions,
[`File.readFile_complete` and `File.readFile_iff`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Reader/Thms.lean)
prove that `Ordered.readFile` returns `File.denote`, the unique table of
the independent mixed relation. The binder recovers the complete schema
in leaf order. Column lengths discharge each group's alignment check.
The reader transposes the groups and concatenates their rows in footer
order. `mixed_read_file` checks both projections of the actual table.
`mixed_file_limit` checks rejection of the same file at a 153-byte cap.

The [mixed Binary projection](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Thms.lean)
maps each request position to its source ordinal, including repetitions.
It preserves names, nullability, group lengths and optional octets. The
native Arrow declaration check accepts the projected rows at positive
depth. If the recursive Binary writer emits these batches, its strict
reader recovers that schema, one batch per group and exactly the projected
table through EOS. Ordinary Binary uses tag 4 and signed 32-bit offsets.
The [regressions](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Examples.lean)
reverse the original file's two fields and read a separate packed Binary
body with null, present empty and present `ff 00 80` slots.

The [flat event converter](../../../Silmaril/Formats/Parquet/FlatProjection/Events/Defs.lean)
requires annotated UTF-8 for BYTE_ARRAY. The
[flat projection writer](../../../Silmaril/Formats/Parquet/FlatProjection/Defs.lean)
uses BinaryView. The [physical tree converter](../../../Silmaril/Formats/Parquet/RecursiveSchema/Tree/Physical/Rows/Events/ToIpc/Defs.lean)
uses the ordinary Binary writer. The
[physical page and chunk laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Physical/Thms.lean)
derive both bound readers' success, original frame order and exact flat
slots from the independent V2 PLAIN witnesses. The supported profile
requires codec 0, absent CRC, matching raw and stored footer sizes,
unindexed PLAIN carriers and explicit reader limits. The stored total
includes every page header. The [154-byte regression](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Physical/Examples.lean)
reads both carriers from the strict snapshot at a zero per-value cap.

`Physical.read_column` identifies a carrier's ordered atoms by footer
ordinal. For a checked tree group with matching flat leaves,
`Physical.project_group` reprojects its rows to those atoms and shows
that converting their leaf payloads gives each independent Binary batch
column, including repeated or reordered requests. The tree reads all
physical leaves before selection.

[`Physical.Batch.projected_batch`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Physical/Batch/Thms.lean)
derives whole IPC input equality from the checked rows. The flat schema
fixes the original paths, unit widths, names, types and nullability.
With a recursive open, matching flat fields, column bounds and successful
group checks, `writer_inputs` proves projected EOS and one exact batch
per footer group. `convert_eq` equates the actual converter with native
emission on the independent schema and batches, including writer errors.
On successful conversion, `convert_readback` gives strict native readback
without a separate group-success premise. The
[conditional mixed-file examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Physical/Batch/Examples.lean)
select b,y,b and zero fields. The latter preserves two empty rows.

[`Physical.Open.open_groups`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Physical/Open/Thms.lean)
derives recursive opening, the exact compiled flat fields, carrier
binding and all physical leaf reads from the file witness and
[explicit eligibility](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Physical/Open/Defs.lean).
Independent Compact spans exclude SchemaElement fields 6 and 10
on the root and all leaves. Each codec-0 chunk declares PLAIN and
may also declare RLE. The profile excludes dictionaries, page indexes
and page CRCs. Group width and total declared slots have explicit caps.
The [154-byte example](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Physical/Open/Examples.lean)
reaches both decoded leaves with no execution premise.
`convert_eq_of_join` leaves the physical row join as the only source
admission premise. [`Rows.joinFor`](../../../Silmaril/Formats/Parquet/RecursiveSchema/Tree/Rows/Defs.lean)
checks the decoded slot budget, assembles rows, checks their count and
projects them back onto the original leaf tapes.

[`Physical.Join.group_join`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Physical/Join/Thms.lean)
discharges that check for the same flat profile. Every tape contains
one typed slot per row. The total equals both width times row count
and the declared slot count. Indexing the assembled rows at any
physical ordinal recovers the independent column, including nulls
and present empty bytes.

`Physical.Join.writer_inputs` derives projected EOS and one exact
batch per footer group from `Physical.Open.Eligible` alone.
`Physical.Join.convert_eq` preserves the native Binary writer's
result, including refusal. The [154-byte examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Physical/Join/Examples.lean)
prove b,y,b and zero-field EOS, b,y converter equality and refusal
of the empty request at a zero-batch limit.

[`Binary.Writer.serialize_file`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Writer/Thms.lean)
derives native schema framing and all checked record frames from
[numeric limits](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Writer/Defs.lean)
on the independent projection. The planner packs validity, INT32
words, signed Binary offsets and opaque data in requested order.
Each record passes the metadata reader, including its explicit row
count at zero width. `convert_serialized` reduces the actual tree
converter to native whole-stream readback and comparison on these
exact bytes.

[`Binary.Readback.convert_file`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Readback/Thms.lean)
discharges both checks under the same source eligibility and numeric
writer bounds. The [recursive V5 schema reader](../../../Silmaril/Formats/Arrow/MetadataWriter/BinarySchema/Thms.lean)
recovers the names, order, nullability and childless INT32/Binary types.
`read_record_at` recovers one complete projected group at any aligned
frame window. Validity distinguishes null from present empty. Signed
offsets delimit the original Binary octets without UTF-8 decoding.
`read_file` consumes one frame per footer group and terminates at the
final eight-byte EOS. `emit_file` proves the depth-limited comparison
accepts these observations. Requests may reorder or repeat positions.
Only a nonempty request needs positive Arrow depth.

The [closed b,y conversion](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Writer/Examples.lean)
passes the final check on the original 154-byte file. The 520-byte
stream reads back with rows (null, 5) and (present empty, null)
through EOS. A 40-byte body budget suffices. Reducing it to 39
refuses record zero. The zero-field request retains both rows in a
200-byte stream at zero depth, slots and body budget.

## Nullable INT32 LIST V2 PLAIN pages

The [canonical three-level LIST](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#L861-L894)
here has an optional outer group, a repeated `list` group and an
optional INT32 `element`. The caller supplies this shape and codec 0.
[Definition levels](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md#L166-L192)
0, 1, 2 and 3 distinguish a null list, an empty list, a null element
and a physical word. Repetition 0 starts a row. Only elements of
a nonempty list can continue it with repetition 1.

The [V2 header](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L742-L779)
counts slots, nonphysical slots and complete rows separately. Pages
start at row boundaries. The raw [hybrid](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L91-L170)
streams have widths 1 and 2, without V1 length prefixes. The
[PLAIN](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L50-L72)
suffix has exactly four little-endian bytes per present signed word.
Codec 0 uses identity for either resolved flag.

[`ListPage.V2Plain.read_page`](../../../Silmaril/Formats/Parquet/ListPage/V2Plain/Thms.lean)
derives the original frame, checksum status, ordered slots, rows and
next cursor from `HeaderWire.WireFrame`, a [body witness](../../../Silmaril/Formats/Parquet/ListPage/V2Plain/Defs.lean)
and numeric limits. The chunk must lie inside the source. The Compact
header fits the header budget. Both body sizes agree and fit the body
cap. Rows, slots and each level stream fit their respective caps.
The slot count is below 2³¹. An optional [IEEE CRC-32](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md#L224-L229)
covers the serialized body only. `crc_flip` proves refusal after a
single-bit body edit with the original checksum. `reconstruct_iff`
characterizes complete rows even independently of the page codec.

The [kernel example](../../../Silmaril/Formats/Parquet/ListPage/V2Plain/Examples.lean)
uses the unchanged 41-byte page at `[4,45)` of a PyArrow 26.0.1
file. Its seven slots encode five rows including both signed extrema.
Synthetic controls exercise a leading continuation, wrong counts and
short extents or budgets. Separate execution checks cover checksummed
and multipage writer output. This page law does not bind a LIST
footer, prove ordered file EOS, or admit MAP, dictionary or compressed pages.

## Nullable INT32 LIST V2 PLAIN ordered files

The opt-in [reader](../../../Silmaril/Formats/Parquet/ListFile/V2Plain/Defs.lean)
admits one [canonical three-level LIST](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#L861-L894).
The [original Compact evidence](../../../Silmaril/Formats/Parquet/ListFile/V2Plain/Wire.lean)
indexes the plaintext footer and all four schema items through STOP.
The optional outer group carries the sole modern LIST arm with an empty
payload and, if supplied, matching ConvertedType. Root, repeated `list`
and optional INT32 `element` carry neither annotation. Strict mode
requires omitted root repetition per [SchemaElement](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L487-L599).
Compatible mode also accepts explicit REQUIRED.

[`original_leaf`, `opened` and `group_at`](../../../Silmaril/Formats/Parquet/ListFile/V2Plain/Thms.lean)
connect schema ordinals 1, 2 and 3 to physical column 0 in every original
group. The [column and group fields](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L1072)
bind the path, codec 0, PLAIN and RLE tags only, slot count and positive
local stored span before the footer. Each [V2 frame](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L742-L779)
starts a fresh row sequence. The chain consumes the entire span and
checks any [CRC](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L830-L857)
over the stored body, including both level streams.

`group_read`, `file_rows` and `eos` derive exact slots, nested rows,
batch cuts, collection and EOS without a successful reader premise.
The [file row count](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1407-L1430)
sums the group rows. A zero-row group still needs a positive span with
at least one frame and produces an empty batch. No groups produce no
batches. File, footer, Compact and depth checks and aggregate group,
row and slot limits precede traversal. Page fuel applies per chunk.
Header, body, row, slot and level limits apply per page. These bounds
do not measure peak memory. `prefix_error` propagates a group error.
`crc_error` derives one directly from a mismatching digest and reports
the group, page and absolute cursor, retaining only earlier groups.

The [kernel witness](../../../Silmaril/Formats/Parquet/ListFile/V2Plain/Examples.lean)
covers the unchanged 225-byte PyArrow file, strict refusal and short
limits. Separate execution checks compare three groups of four pages
each with and without CRCs. Synthetic controls edit annotations, path,
counts, spans and a later body. This profile excludes page-less chunks,
dictionary, index and bloom offsets, external data, compression and MAP.
It supplies no cross-chunk layout certificate or IPC conversion.

### Typed Arrow observations for the canonical LIST

The separate [ToArrow adapter](../../../Silmaril/Formats/Parquet/ListFile/V2Plain/Arrow/Defs.lean)
uses the same original file evidence and root policies.
[`names` and `eos`](../../../Silmaril/Formats/Parquet/ListFile/V2Plain/Arrow/Thms.lean)
derive positional recursive Arrow events and the collected typed table.
The parent keeps schema item 1's name. The child keeps item 3's name,
`element`. The root and repeated `list` wrapper contribute no Arrow
field. The [Field names](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L520-L539)
are optional in Arrow. This adapter supplies both. The parent and
[signed Int32](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L159-L163)
child are nullable. `cell_injective`, `erase_batch`, `erase_table`
and `cuts` preserve nested values and distinguish null lists, empty
lists and null elements. An admitted zero-row group contributes one
empty batch. An absent group contributes none.

`convert_eq` delegates complete traces to the existing recursive
[IPC writer](../../../Silmaril/Formats/Arrow/RecursiveSchema/Stream/Events/ToIpc/Thms.lean).
**Conditional on target emission**, `readback` recovers the same typed
events and table and certifies the [V5 stream](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1470-L1503)
through terminal EOS. Numeric sufficiency for emission remains open.
Target batch count, schema fields and depth, per-message byte caps,
per-record rows and physical slots, and signed 32-bit
[List offsets](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L557)
are separate from source limits. There is no aggregate output byte cap.
`crc_error` preserves completed typed groups and returns an error with
their observations and no bytes, regardless of target limits.

The [kernel examples](../../../Silmaril/Formats/Parquet/ListFile/V2Plain/Arrow/Examples.lean)
reuse the original 225-byte source for typed projection and refusals.
Multigroup IPC emission and PyArrow cross-reads are execution checks.

## Canonical INT32 MAP V2 PLAIN sibling chunks

The pinned [MAP rules](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#L1006-L1063)
place the required key first in repeated `key_value`. The value, when
declared, is second. The isolated [paired reader](../../../Silmaril/Formats/Parquet/MapPage/V2Plain/Defs.lean)
takes two caller-selected spans for an optional MAP with a required INT32
key and optional INT32 value. Codec 0 and the leaf interpretation are
caller obligations. This layer does not bind the [MAP annotation](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L487-L492),
paths, ordinals or counts to a footer.

Each [original chunk witness](../../../Silmaril/Formats/Parquet/MapPage/V2Plain/Wire.lean)
starts at its own positive in-file span and ends at its exact stop.
[V2](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L741-L779)
pages begin at row boundaries. Raw repetition and definition streams
precede four [PLAIN](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L50-L72)
little-endian bytes per present signed word. Any [CRC](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L830-L857)
covers the entire stored body. Each leaf has its own page-count limit
and per-page header, body, row, slot and level bounds.

In both leaves, definition 0 means null map and 1 means present empty.
For actual entries the key must be present at 2. Key definition 3 is
refused. The value is null at 2 and present at 3, reusing the LIST page
law. [`page_at`, `chunk`, `pair_iff` and `shape_error`](../../../Silmaril/Formats/Parquet/MapPage/V2Plain/Thms.lean)
derive exact readback and characterize alignment by ordered parent
nullness and entry counts after flattening each sibling independently.
No common page cuts or successful decoder premises are needed.
Physical pairs keep their order and duplicates. `last_wins` and
`missing_iff` give the specified logical lookup, including a last null.
Duplicate keys do not imply multimap semantics.

The [kernel example](../../../Silmaril/Formats/Parquet/MapPage/V2Plain/Examples.lean)
uses unchanged PyArrow chunks and a synthetic value-side swap of null
and empty markers. Separate executions exercise five key pages against
one value page per group, with and without CRCs. The following layer supplies
the footer and ordered traversal.

## Canonical INT32 MAP V2 PLAIN ordered files

The opt-in [file reader](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Defs.lean)
requires exactly five original [schema items](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L487-L599).
The optional parent carries only modern MAP (union arm 2, empty payload)
and, if present, matching [ConvertedType MAP](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L49-L60).
Root, repeated wrapper and both INT32 leaves have no converted or logical
type. Strict mode requires omitted root repetition. Compatible mode
also accepts explicit REQUIRED. Neither policy implements the broader
[legacy rules](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#L1052-L1063)
for alternate names or MAP_KEY_VALUE, or accepts converted-only MAP.

[Original Compact evidence](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Wire.lean)
ties schema indices 3 and 4 to physical columns 0 and 1 at each
[group ordinal](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L1072).
The paths are the outer name followed by `key_value.key` (required)
or `key_value.value` (optional). Both local spans start at the original
data page offset and end after the declared stored bytes, before or at
the footer. Both list PLAIN and RLE only, use codec 0 and have no
dictionary, index or bloom offsets. Each sibling supplies its own
complete V2 frames, rows and stored-body CRC evidence when present.

[`original_leaves`, `group_at`, `reconciled` and `eos`](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Thms.lean)
derive ordered native batches and the collected table without successful
parser or reader premises. Paired projections preserve every entry and
the last-wins lookup above. Each sibling counts one slot per null or
empty map, otherwise one per entry. Group cuts sum to the
[file row count](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1407-L1430).
Zero rows still require a positive span and at least one frame on each
side and yield one empty batch. No groups yield no batches. File,
footer, Compact and schema depth checks and aggregate group, row and
both-leaf slot caps are separate from per-chunk and per-page limits.
No peak allocation bound is claimed.

`prefix_error` propagates a group error with exactly the completed
groups. `alignment_error` derives a refusal from unequal row shapes.
`crc_error` derives the indexed error, side and absolute cursor from
an original bad digest after valid pages. A value-side failure requires
a complete key chunk because keys are read first.

The [kernel example](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Examples.lean)
binds the unchanged 348-byte PyArrow 26.0.1 file through EOS, with
strict-root, aggregate-limit and synthetic alignment refusals. Separate
executions compare three groups with unequal sibling page cuts, with
and without CRCs, and corrupt either sibling in the second group.
Layout totals and span separation, alternative repetitions, omitted
values, dictionary, compression and Arrow IPC remain separate.

### Typed Arrow Map events

The [event adapter](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Defs.lean)
retains the optional parent's name and uses a distinct Map declaration.
Arrow's [Map contract](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L118-L146)
requires a nonnullable entries Struct with a nonnullable first child
for the key. This profile uses signed Int32 keys and nullable signed
Int32 values. It chooses the conventional names `entries`, `key` and
`value`, which Arrow does not mandate. The Parquet wrapper is named
`key_value`. The root contributes no Arrow field. `keysSorted=false`
makes no ordering promise.

Arrow delegates hashability and uniqueness to the application.
[Parquet specifies last-wins lookup](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#L1047-L1051).
Native ordered pairs may repeat a key. This adapter accepts only
distinct keys within each map, without sorting or deduplication.
[`lookup_eq`, `find_last` and `find_missing`](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Thms.lean)
prove agreement on that domain, including a present null versus a
missing key. This local policy does not classify all Arrow inputs.

Under either root policy, `eos`, `erase_groups`, `erase_table` and
`cuts` derive the exact typed trace and table from original source
evidence, source limits and per-map uniqueness. Null and empty maps
stay distinct. Each framed empty group yields an empty batch. A file
without groups yields none. `duplicate_iff` applies after native EOS.
`alignment_error` and `crc_error` return the indexed source error and
completed native groups before checking target uniqueness. The error
carries no successful typed trace.

The [kernel examples](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Examples.lean)
refuse the unchanged duplicate-bearing PyArrow file and admit synthetic
unsorted rows. Separate executions compare multigroup files and later
errors. This layer uses generic typed events only. Arrow describes a
[List-of-Structs layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L162)
and distinct [Map and List type tags](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L467).
The recursive IPC kind reader and writer lack Map. The conditional
LIST roundtrip above supplies no Map byte guarantee.

### Independent Arrow Map IPC input

The separate [IPC stream reader](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/Defs.lean)
reuses the public [Map schema and record laws](../../../Silmaril/Formats/Feather/V2/MapInt32/Thms.lean).
`SchemaBytes` and `schema_eq` bind the V5 little-endian schema before
any record. This profile requires a nonempty parent name, Map tag 17,
omitted or explicitly false `keysSorted`, and the exact conventional
names and nullability above. List tag 12 cannot supply this declaration.

[Independent stream evidence](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/Wire.lean)
starts at byte zero. The schema has no body. Each uncompressed record
begins at the previous end. `FrameAt`, `RowsAt` and `record_iff` bind
four [preorder nodes](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1310-L1319)
and seven buffers. Both signed leaves cover every entry. The map uses
normalized 32-bit [offsets](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L557).
Entries hidden by null maps count toward the physical budget.
The reader requires the explicit eight-byte [EOS marker](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1505-L1507)
at the exact end, including when there are no records. Arrow also
allows closing a stream interface.

[`physical_eq`, `admitted` and `cuts`](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/Thms.lean)
derive exact records, typed events and collection. Empty records retain
their cuts. Uniqueness is checked per visible map only after complete
readback. Later record, truncation and trailing-byte errors take
precedence. `record_bounds` separates per-message byte and per-record
row and node limits from `budgets` and `serialized`, which bound the
record count, total rows, physical entries and entire input length.

`agreement` equates the two typed traces given independent IPC and
Parquet evidence for the same name and ordered groups of unique-key
rows. No parser or emission success premise is needed. The [conversion bridge](#canonical-parquet-map-to-arrow-ipc)
constructs the target evidence for canonical Parquet MAP files.

[Kernel examples](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/Examples.lean)
cover unchanged PyArrow streams with unique keys, duplicate keys or no
records, and a synthetic missing EOS. Separate executions exercise
multiple cuts, empty records, hidden entries and malformed metadata.

### Canonical Arrow Map schema emission

The opt-in [schema writer](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/SchemaWriter/Defs.lean)
constructs V5 little-endian metadata directly. It uses the
[Map declaration](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L118-L146)
with tag 17 and omitted `keysSorted` (false). This profile fixes the
conventional child names. The nullable parent has a required `entries`
Struct with required `key` and optional `value`, both
[signed Int32](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L159-L162).
The schema makes no assertion about uniqueness or the contents of any record.

For a nonempty parent name of `n` UTF-8 bytes, this spelling uses
`align8(317 + n)` metadata bytes and no body. The
[signed length prefix](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1232-L1252)
fits exactly when `n ≤ 2^31 − 325`. The writer separately checks the
metadata cap, room for four field declarations and the serialized byte
cap including the eight-byte envelope and the entire continuation.

[`prepend_iff`, `schema`, `header` and `suffix`](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/SchemaWriter/Thms.lean)
give numeric admission, independent schema evidence and the original
continuation at the exact next cursor. Well-formed byte storage alone
does not certify the continuation as records or EOS. With just the
eight-byte EOS, `schema_only` and `readback` derive complete stream
evidence and typed readback. `no_groups` proves agreement with an
independently witnessed Parquet file without groups under either root
policy. A zero-row group needs its own record.

[Kernel examples](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/SchemaWriter/Examples.lean)
check a Unicode name, one-short caps, numeric overflow and missing EOS.
Separate PyArrow executions read generated schema-only streams and
combine a generated schema with PyArrow's own serialized records.

### Canonical Arrow Map body emission

The separate [body writer](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/BodyWriter/Defs.lean)
packs one little-endian signed Int32 Map column in
[preorder](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L86-L100).
The four nodes describe the parent, entries Struct, key and value.
For `n` rows and `m` stored entries the seven
[descriptor lengths](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L548-L559)
are `ceil(n/8), 4(n+1), 0, 0, 4m, ceil(m/8), 4m`.
Each piece is followed by zero padding to the next eight-byte boundary.
The required entries and key omit their validity bytes. Each nullable
value has a [complete physical slot](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L343-L369).
This writer chooses zero for a masked word.

[`packing`, `offset`, `segment`, `parent_bit` and `words`](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/BodyWriter/Thms.lean)
recover the ordered windows, signed offsets, validity and raw words.
Null and empty maps repeat the previous offset with different validity.
The writer stores no hidden entries under null parents, although the
[List layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L541-L553)
permits them. All pairs, including duplicate keys, count toward `m`.
Even with zero rows the sole offset is zero and the padded body occupies
eight bytes.

`emit_iff` and `widths` separate signed 32-bit endpoints and signed
64-bit node and buffer bounds from per-body row, entry and byte caps.
`rows` yields independent `MapInt32.RowsAt` on any well-formed carrier
of the emitted octets when `m < 2^31`. `admitted` derives emission and
physical readback from numeric admission alone. Semantic uniqueness,
record framing, cumulative caps and source conversion remain separate.

[Kernel examples](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/BodyWriter/Examples.lean)
include signed extrema, duplicates, zero rows, zero entries and
short or overflowing limits. External executions frame these bodies
with public IPC builders and cross-read them with PyArrow and Rust.

### Canonical Arrow Map record emission

The opt-in [record writer](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/RecordWriter/Defs.lean)
uses the shared `StreamWriter.emitFrame`. It emits one uncompressed
little-endian V5 [RecordBatch message](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L151-L160).
The [continuation word and padded metadata length](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1232-L1252)
occupy eight bytes. In this spelling the metadata occupies 280 bytes.
Its four [nodes](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L34-L43)
start at byte 96 and its seven descriptors at byte 168, relative to
the metadata start. There is no custom metadata,
[compression or variadic buffer count](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L86-L119).

[`original`, `emit_metadata`, `shared` and `emit_iff`](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/RecordWriter/Thms.lean)
derive independent `Temporal.Metadata.BatchAt` and checked emission
from numeric admission. Metadata alone certifies no payload.
Preflight requires the body widths and per-record row, physical entry
and byte caps above, room for four nodes and at least 280 metadata bytes.

`placement`, `slices` and `witnesses` give exact prefix and suffix
preservation, `MapInt32.FrameAt` and `RowsAt` at an aligned subtree
of any well-formed carrier. The next cursor advances by 288 plus
the padded body length, including 296 bytes for a zero-row record.
`selected` gives `Ipc.Record` for the caller's field. Names and the
Map declaration come from a separate schema. `read_iff` and
`short_counter` check incoming row and physical entry counts against
the reader's limits. They impose no uniqueness requirement.
Stream assembly, terminal EOS and source conversion are separate.

[Kernel examples](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/RecordWriter/Examples.lean)
cover nonzero placement, zero rows, short caps and overflow.
Separate PyArrow and Rust executions read single-record streams
assembled externally and compare the full frame against reference bytes.

### Canonical Arrow Map stream emission

The standalone [stream writer](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/StreamWriter/Defs.lean)
takes a nonempty name and ordered groups of nullable maps. It uses
the canonical little-endian V5 [schema followed by records](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1470-L1480)
and writes the explicit [eight-byte EOS](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1500-L1507)
at the exact end. There is one uncompressed record per group.

[`emit_iff` and `budgets`](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/StreamWriter/Thms.lean)
separate cumulative record, row, physical entry and serialized byte caps
from schema and per-record widths and limits. Total bytes equal the
schema envelope and padded metadata, plus 288 and the padded body
length for each record, plus EOS. Even a schema-only stream requires
room for four declarations in this writer. A refusal concerns this
spelling and these caps. It makes no claim about other Arrow encodings
or peak allocation.

`wire` constructs independent header, chain and terminal evidence.
`cut`, `positions` and `resume` bind every aligned cursor to the
unconsumed suffix and the exact counters for the completed prefix.
`empty_record` proves that inserting a zero-row batch adds 296 bytes.
`readback` recovers every physical pair in order, including duplicate
keys. `typed` and `cuts` preserve the complete typed observation
on the [unique-key domain](#typed-arrow-map-events). `duplicate`
gives physical success and typed refusal without deduplication.

[Kernel examples](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/StreamWriter/Examples.lean)
cover multiple cuts, resumed reading, duplicates and independent short
caps. PyArrow and Rust executions cross-read complete emitted streams.
This layer takes rows directly and performs no Parquet conversion.

### Canonical Parquet MAP to Arrow IPC

The opt-in [bridge](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/Bridge/Defs.lean)
runs `ToArrow.read` to completion before calling `StreamWriter.emit`.
It uses the [original file profile](#canonical-int32-map-v2-plain-ordered-files)
under either root policy. Strict requires omitted root repetition.
Compatible also permits explicit REQUIRED. Both require the canonical
optional [MAP](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#L1012-L1051)
with local codec-0 V2 PLAIN INT32 siblings. Their page cuts may differ.
The nonempty outer name is preserved. Parquet `key_value` becomes
the required [Arrow Map](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L118-L146)
`entries` Struct with required `key`, nullable `value` and
`keysSorted=false` on the parent. Duplicate keys within one map
cause refusal after native EOS. The bridge never sorts or deduplicates.

Given an independent `File` and `Origin.admitted`,
[`convert_iff` and `roundtrip`](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/Bridge/Thms.lean)
derive actual emission from per-map uniqueness and `StreamWriter.Fits`.
They construct `Wire` through exact terminal EOS and equate typed
readback with the original trace. Signed pairs retain their order.
A null map, an empty map and an entry with a null value remain distinct.
Each group yields one record. A zero-row group requires a positive
framed span on both sides and contributes 296 bytes. No groups yield
only the schema and EOS.

`budgets` keeps the [source page and slot limits](#canonical-int32-map-v2-plain-sibling-chunks)
separate from [target record and stream limits](#canonical-arrow-map-stream-emission).
A null or empty map costs one slot on each source leaf and no target
entries. The byte cap includes all envelopes, padding and EOS.
`crc_error` and `alignment_error` retain exactly the completed native
groups even when they contain duplicates. These indexed errors,
duplicate refusal and target refusal return no IPC bytes. This is a
return-value guarantee. Layout certification remains independent.

[Kernel examples](../../../Silmaril/Formats/Parquet/MapFile/V2Plain/Arrow/Ipc/Bridge/Examples.lean)
cover the unchanged duplicate-bearing file, typed unique rows and
short caps. Separate kernel replay binds the unique rows to a second
unchanged 348-byte PyArrow file and proves conversion at 712 bytes
and refusal at 711. PyArrow and Rust cross-reads, multigroup cases
and synthetic later corruptions are execution checks.

## Per-chunk UNCOMPRESSED and SNAPPY

The [independent mixed-codec file](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Defs.lean)
uses the same strict footer profile. Every chunk supplies byte-bound
V2 frames, mask and PLAIN value witnesses, the footer codec and both
size budgets. Repetition length is zero. Definition bytes stay raw.
An omitted or true compression flag selects the footer codec. False
selects the identity and requires equal stored and expanded sizes.
[`PageBody.decode_snappy_iff`](../../../Silmaril/Formats/Parquet/PageBody/Thms.lean)
accounts for the entire raw block and both suffix lengths.
A Snappy CRC, when present, covers the original stored body including
levels. Codec 0 still rejects CRCs.

The [admission laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Thms.lean)
derive page, bound-column and whole-file success, inclusion in
`Ordered.Codec.valid`, required presence and positional Binary row
agreement. [`File.readGroups_emit` and `File.readFile_ipc`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Binary/Thms.lean)
connect the actual ordered group walk to the checked native writer and
reader. [`Binary.Readback.emit_groups`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Readback/Thms.lean)
needs aligned groups, presence of every requested required slot and
the same [numeric IPC bounds](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Writer/Defs.lean).
The two profiles derive presence from their page masks. The reader
recovers the projected schema and one batch per footer group through
strict EOS. Reordered, repeated and zero-field requests preserve each
group's row count. Flattened rows equal the projection of the ordered
table. The [two-group writer example](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Writer/Examples.lean)
retains an empty group, duplicates a column containing null, empty
and non-UTF-8 values, and refuses a one-batch limit.

The [156-byte example](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Examples.lean)
keeps y uncompressed. An overlapping Snappy copy expands the b suffix
to a single empty length word. The table equals the 154-byte original.
Direct native emission of its b,y rows produces a 520-byte stream
with strict readback. The physical tree BYTE_ARRAY binder requires
codec 0. The ordered reader and native writer are composed directly.

The pinned [PageHeader sizes](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L834-L838)
exclude the header. Both [ColumnMetaData totals](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L925-L930)
include each original header. [`Slots.sizes`, `Column.parts` and `Column.exact_iff`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Sizes/Thms.lean)
count every header and raw level prefix once in each chunk total.
The expanded suffix contributes four bytes per present INT32 or
four bytes plus the payload length per present BYTE_ARRAY. Nulls
consume no suffix bytes. Contiguous framing determines the stored
total. [`File.ExactSizes`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Sizes/Defs.lean)
requires the expanded total to match the original framed pages of
every chunk. `File.accounted_ipc` transfers both footer caps to the
actual chunk sizes and retains ordered table and native IPC admission.

The ordered reader caps both declarations without checking the
expanded sum. [`size_boundary`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Examples.lean)
changes only the b declaration from 27 to 26. The same table is
admitted, but no independent witness for those bytes at the same
limits satisfies `File.ExactSizes`. The separate recursive
[plain leaf reader](../../../Silmaril/Formats/Parquet/RecursiveSchema/Repeated/PlainLeaf/Chunk/Defs.lean)
checks the expanded sum for its supported carriers.

The pinned [RowGroup fields](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1075)
specify columns in schema order, required expanded bytes (field 2)
and optional stored bytes (field 6). [`Layout.groupTotals_iff`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Layout/Thms.lean)
proves that with exact chunk sizes, summing the signed column totals
is equivalent to counting the original headers and bodies across
all chunks in the group. Gaps between chunks contribute nothing.
The ordered reader checks the sign of field 2 but compares neither
group field with the column sums.

The [format glossary](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md#L72-L85)
guarantees contiguous chunks and gives no physical structure guarantee
for a row group. Pages within a chunk are [back to back](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md#L207-L218).
The [file diagram](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md#L92-L121)
illustrates one placement. [`Layout.DisjointChunks`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Layout/Defs.lean)
is an additional local-file restriction. It compares all pairs of
original half-open chunk spans within and across groups, allowing
touching endpoints, gaps, interleaving and either physical order.
The ordered reader checks each interval individually and can admit
reused spans. `File.LocalLayout` conjoins separation, group sums and
exact chunk sizes. `File.layout_ipc` proves exact accounting and
separation of the actual page extents before positional projection,
with the same table, native bytes and strict readback.

The [boundary examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/V2Plain/Examples.lean)
cover absent, correct and incorrect stored declarations, an incorrect
expanded declaration, duplicate spans and one-byte overlap. The
restriction covers page-data spans only. Auxiliary offsets, other
codecs, logical or nested types and standard-wide completeness remain
outside this layout theorem.

Pinned references: [Parquet file and pages](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md), [Thrift IDL](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift), [Encodings](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md), and [Logical types](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md).

## Flat V2 dictionary INT32

The pinned [dictionary encoding](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#DICTIONARY)
and [page headers](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L726-L779)
specify one leading dictionary per dictionary-encoded chunk, PLAIN entries,
and a width octet (at most 32) followed by hybrid IDs. V2 levels are raw.

[`DictionaryChunk.V2.ColumnWire`](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Defs.lean)
binds the declared dictionary and first-data offsets to the original bytes.
It covers codec 0, one PLAIN INT32 dictionary, and one or more CRC-free
RLE_DICTIONARY data pages with no repetition section. Required pages have
no definition bytes. Optional pages use a width-one mask. Only present slots
consume IDs. The entire suffix is accounted for, including permitted final
packed padding. Both compression flag values have the same meaning for codec 0.
The dictionary header uses outer fields 1, 2, 3 and 7 in order, without CRC.
The optional sorted flag is retained. The proof does not certify sortedness.

Under the explicit chunk, page and index budgets,
[`read_wire`, `scanColumn_wire` and `readColumn_wire`](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Thms.lean)
derive the actual framed chunk, ordered nullable slots and opt-in snapshot
column read. The [PyArrow example](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Examples.lean)
reuses two entries across two pages and checks range and trailing-byte errors.

The [independent file witness](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Defs.lean)
binds every original footer group and leaf ordinal to its own chunk witness.
It requires the complete Compact footer, strict interval and schema checks,
and a [root without a repetition field](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L535-L537).
Under the additional file and group budgets,
[`File.readGroups` and `File.readAll_eos`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Thms.lean)
recover the ordered groups, one batch per group and the complete table.
`File.scan` preserves logical filtering and ordered projection after the
full read. The opt-in IPC converter uses the full physical descriptor,
including nullability. `File.convert_eq` preserves writer refusals.
`File.readback` requires primitive Arrow writer admission.

The [strict two-group example](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Examples.lean)
has different dictionaries at offsets 4 and 45. ID 0 resolves to 7 and then 9.
An in-bounds offset one byte past the second data header start fails the
group read. PyArrow 26.0.1 reads this hand-assembled file. Its own writer
marks the root required, which the native reader accepts and the strict
file witness excludes.

The pinned [ColumnMetaData fields 2, 6 and 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L930)
describe the set of encodings used and both page totals including headers.
[`Layout.covers_iff`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Layout/Thms.lean)
proves that covering every page tag and nonempty raw level section requires
PLAIN (0) for the dictionary, RLE_DICTIONARY (8) for the width-prefixed
hybrid IDs and RLE (3) for an optional column with positive row count.
This includes all-null columns. Required columns have no level bytes.
The test checks inclusion. It imposes no list order and does not certify
that every additional tag is used or valid.

`Layout.sizes` counts the dictionary header and four bytes per entry, then
each data header, raw definition section, width octet and run suffix once.
Both physical totals equal the stored declaration for codec 0. Agreement
of the expanded declaration requires a separate check. `Layout.declared_iff`
relates that check and encoding coverage to the actual frame sequence.
For [RowGroup fields 2 and 6](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1075),
`Layout.groupTotals_iff` equates footer sums with frame sums once each
column is accounted for. The stored group total is optional.

[`File.LocalLayout`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Layout/Defs.lean)
also requires pairwise disjoint half-open page-data spans across all
original positions. This local restriction allows gaps, touching endpoints
and either physical order. `File.layout_iff` proves equivalence with
accounting and separation over the chunks returned by `Page.readChunk`.
`File.layout_eos` adds exact ordered native batches and the table under
the existing file and group limits.

The native column scanner ignores changes to the encoding list and the
expanded declaration (`Layout.scanColumn_declarations`). Native EOS can
also occur with incorrect group totals or reused spans. The
[layout examples](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Layout/Examples.lean)
check the strict 41-byte chunks and a separate 80-byte PyArrow chunk
whose optional slots still decode when RLE is omitted from its declaration.
The dictionary-only file and layout theorems above use tag 8 on every data page.
Auxiliary index contents, other codecs and dictionary BYTE_ARRAY remain
separate.

### PLAIN fallback within a dictionary chunk

The pinned [encoding rules](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#DICTIONARY)
describe fallback when the dictionary grows too large. The
[dictionary header rule](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L726-L739)
requires a single leading dictionary for a partly or completely
dictionary-encoded chunk. These passages specify neither a size threshold
nor a ban on subsequent indexed pages.

[`DictionaryChunk.V2.Fallback.ColumnWire`](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Fallback/Defs.lean)
allows any nonempty sequence of CRC-free V2 data pages tagged 8 or 0
after one PLAIN dictionary. Each indexed page uses the same entries.
Each PLAIN page carries exactly four little-endian bytes per present
value, which need not occur in the dictionary. Both use raw definition
levels for optional slots. A null consumes neither an ID nor a word.
Required pages have no levels. The original codec-0, offset, framing,
row and byte limits apply. Only indexed pages use the ID limits.

[`of_indexed`, `read_wire`, `scanColumn_wire` and `readColumn_wire`](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Fallback/Thms.lean)
embed the dictionary-only witness and derive native chunk and opt-in
column reads in wire order. The [PyArrow 26.0.1 example](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Fallback/Examples.lean)
uses an eight-byte dictionary limit. Its chunk spans [4, 93), with the
indexed page at 26 and the PLAIN page at 55. Each data page has one
null among four slots. Changing the ID width to 33 fails the column
read. PyArrow's root repetition is outside the strict file witness.

The [strict fallback file witness](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Fallback/Defs.lean)
binds the original Compact footer and validated flat schema to one
independent chunk at each group and leaf ordinal. Under the file and
group budgets, [`File.readGroups` and `File.readAll_eos`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Fallback/Thms.lean)
derive snapshot opening, exact ordered groups, one batch per group and
the independent table. `File.scan` filters and projects after the full
read. `File.convert_eq` preserves primitive writer refusals. IPC
`File.readback` still requires writer admission.

[`Layout.covers_iff`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Fallback/Layout/Thms.lean)
requires PLAIN for the dictionary, RLE_DICTIONARY only if an indexed
page occurs, and RLE for nonempty optional levels. It checks inclusion
without certifying extra tags. `Layout.sizes` counts original headers,
dictionary entries, raw definitions and either the width and ID runs
or the PLAIN words. `Layout.declared_of_wire` makes one declaration
check per ordinal sufficient. `File.layout_iff` and `File.layout_eos`
extend the independent expanded and group totals and local half-open
separation checks above. Physical chunk order is unrestricted.
Native EOS alone does not imply these checks.

The [strict 165-byte example](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Fallback/Examples.lean)
retains the same optional chunk and supplies a 64-byte footer with
absent root repetition and both group totals. The kernel checks its
layout and eight-row batch through EOS. Omitting tag 8 leaves the
native column unchanged but fails coverage. A column with only PLAIN
data after its dictionary needs no tag 8. The fallback layout theorem requires a leading
dictionary in every chunk.

### Dictionary and dictionary-free chunks

[ColumnMetaData fields 9 and 11](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L935-L942)
locate the first data page and the optional dictionary page.
[`V2.Mixed.Chunk.Wire`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Mixed/Defs.lean)
binds one of two exclusive cases at every original group and leaf
ordinal. With a dictionary offset, the leading dictionary serves that
chunk alone and each V2 data page uses tag 8 or 0. Without it, the
first data header starts the chunk and every page uses PLAIN.
Both cases cover local, CRC-free, uncompressed flat INT32 with
required or optional slots, exact spans and no index page.

The opt-in reader checks path, type, count and codec before choosing
a scanner by offset presence. The dictionary-free scanner permits only
tags 0 and 3 in the footer and requires 0 for positive row counts.
It does not require 3 even when optional definition bytes occur.
These are reader admission conditions. They do not certify that the
declaration covers every encoding used by the frames.

[`Chunk.Wire.frames`, `readColumn_wire` and `File.readAll_eos`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Mixed/Thms.lean)
derive branch-specific framing, original slots, ordered native groups
and the independent table through EOS. The entire physical input is
read before logical projection. The [strict 193-byte example](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Mixed/Examples.lean)
has a required leaf, an indexed first group and two dictionary-free
PLAIN pages in the second. A false dictionary offset at 45 preserves
the interval but returns a dictionary error without retrying PLAIN.
A separate PyArrow 26.0.1 comparison selects dictionary fallback for
one optional leaf and PLAIN for another. Its root repetition lies
outside the strict witness.

[ColumnMetaData fields 2, 6 and 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L912-L930)
describe the encodings used and both header-inclusive chunk sizes.
[`Mixed.Layout.covers_iff` and `sizes`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Mixed/Layout/Thms.lean)
relate these declarations to the original frames. Tag 0 covers the
leading dictionary or the dictionary-free PLAIN pages. Tag 8 is needed
only if an indexed page occurs. [V2 levels use RLE without a length
prefix](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L740-L774).
Nonempty level sections require tag 3, exactly for optional leaves with
positive row count here, including all-null columns. Coverage checks
inclusion and leaves unused tags to the separate scanner policy.

Strict local intervals require positive stored size. `plain_nonempty`
and `empty_span` distinguish a zero-row PLAIN page from a zero-byte
chunk. The page still uses tag 0 and contributes its header to both
totals. With no level bytes, it needs no tag 3. The scanner can admit
an empty encoding list at zero rows. `plain_without_levels_tag` shows
that advertising only PLAIN at positive optional row counts preserves
native slots but fails coverage.

[`Mixed.File.LocalLayout`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Mixed/Layout/Defs.lean)
compares the expanded declaration with the stored size, checks coverage
and sums the declarations for [RowGroup fields 2 and 6](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1075)
(field 6 when present). It also requires pairwise separation of the
local page-data spans. This additional restriction allows touching
endpoints, gaps and either physical order. `File.layout_iff` equates
these checks with accounting and separation on the exact frames read
at each original ordinal under that scanner's framing limits.
`File.layout_eos` combines layout with independent source budgets.

The [kernel examples](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Mixed/Layout/Examples.lean)
check the 41- and 50-byte chunks of the strict file, a readable chunk
with the wrong expanded size, group totals, repeated spans and a
21-byte zero-row header. In executable full-file controls, native EOS
also survives incorrect totals, reused spans and missing used tags.
`File.readback` still requires primitive writer admission. Auxiliary
index contents, compression, dictionary BYTE_ARRAY and other encodings
remain separate. Default dispatch is unchanged.

### Raw Snappy dictionary chunks

The [compression rules](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md)
apply the column codec to the whole dictionary body. For
[V2 data](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L740-L780),
levels stay raw. An absent or true flag selects raw Snappy for the
value suffix. False selects the original suffix without decompression.

[`DictionaryChunk.V2.Snappy.ColumnWire`](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Snappy/Defs.lean)
binds a local codec-1 flat INT32 chunk to both original offsets, one
leading PLAIN dictionary and a nonempty chain of CRC-free data pages.
Each page independently uses tag 8 or 0. Hybrid IDs and PLAIN words
consume only present slots. The wire imposes no ordering of these tags.

[`body_wire` and `ColumnWire.slots`](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Snappy/Thms.lean)
derive the shared page-body relation and the exact ordered slots under
explicit framing, stored and expanded byte, entry, level, ID and row
bounds. The proof uses the signed-word entry reader from the DATE
module without a logical annotation. It sets the original header
parameters' codec to the footer codec for the existing page decoders.
`ColumnWire.unique` fixes the dictionary, original frames and slots.
`sizes` counts each header and raw prefix once in both totals.
`declared_iff` compares the expanded declaration and used tags against
the frames. The stored total follows from the span.

The [kernel examples](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Snappy/Examples.lean)
cover PyArrow 26.0.1's 91-byte optional chunk and a 93-byte variant
with compressed IDs. Both expand to 89 header-inclusive bytes and
yield the same eight slots. The examples permit arbitrary trailing
bytes. The PyArrow footer has explicit root repetition. Separate
executable comparisons use strict footers with absent root repetition.

The separately imported [`Snappy.Scanner.scanColumn`](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Snappy/Scanner/Defs.lean)
takes the source bytes, footer start, field, group row count, column
metadata, dictionary/page limits and two header-inclusive chunk caps.
It checks the signed declarations and the original interval, using
unbounded integer arithmetic. Before decoding it compares the expanded
frame sum with the declaration, checks the data offsets and slot count,
and requires tag 0, tag 8 for indexed pages and tag 3 for nonempty
levels. Extra advertised tags are unchecked. The payload readers bound
each actual expansion. A page failure returns an error without retry.

[`Scanner.scanColumn_ok_iff`](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Snappy/Scanner/Thms.lean)
characterizes success and exact ordered slots for an independent
`ColumnWire` by `Declared` and the two chunk caps.
`scanColumn_accounted` recovers original framing, both offsets, used-tag
coverage, header-inclusive sizes, caps and row count from success alone.
It does not establish a full independent wire witness or validate the
supplied metadata against a file footer. The [scanner examples](../../../Silmaril/Formats/Parquet/DictionaryChunk/V2/Snappy/Scanner/Examples.lean)
kernel-check both chunks at exact caps and refuse a one-byte shortfall,
an incorrect expanded declaration and a misplaced data offset.

`ColumnWire.refused` still applies to the original dictionary scanner
and flat opt-in snapshot reader. Neither dispatches to the new scanner.

### Raw Snappy dictionary files

The separately imported [`Snapshot.FlatInt32Dictionary.V2.Snappy.readAll`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Snappy/Source/Defs.lean)
opens one checked snapshot, derives its physical fields and reads every
original group and leaf ordinal. Each column uses the bounded codec-1
scanner with a fresh dictionary. A scanner error identifies the group and
column and retains only earlier complete batches.

The independent [`Snappy.File`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Snappy/Defs.lean)
requires exact Compact footer bytes, an absent root repetition, distinct
flat required or optional INT32 leaves, and a declared dictionary-backed
wire at each position. [`File.readGroups` and `File.readAll_eos`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Snappy/Thms.lean)
derive opening, the original descriptor, one ordered batch per group and
the collected table through EOS under file, group and per-chunk limits.
The executable uses the existing flat schema policy, which also accepts
the explicitly required root written by PyArrow. That form is outside
this strict witness.

Local sizes and used tags are checked by the scanner. `File.layout_iff`
separately equates the required expanded and optional stored group totals
plus pairwise disjoint local spans with accounting and separation of the
original page frames. Neither group-sum equality nor separation follows
from EOS. There is no physical ordering requirement.

The [169-byte strict example](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Snappy/Examples.lean)
proves both layout and EOS. Reducing the expanded chunk cap from 89 to
88 bytes gives a read error without a batch. This source has no IPC
conversion or mixed-codec dispatch. The codec-0 dictionary IPC theorem
still requires writer admission.

### Per-chunk codecs for flat INT32

Pinned [ColumnMetaData fields 4, 9 and 11](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L943)
give the codec, absolute first data offset and optional dictionary
offset for each column chunk. A [dictionary](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L726-L737)
is unique and leads a dictionary-encoded chunk.

[`Snapshot.FlatInt32Dictionary.V2.Codec.readAll`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/Source/Defs.lean)
reuses the snapshot opener and chooses a reader at each original group
and leaf ordinal. Codec 0 uses the existing offset-based reader and
its PLAIN or dictionary limits. Codec 1 requires a dictionary offset
and uses the Snappy scanner with both header-inclusive chunk caps.
Other codecs fail. No error triggers a retry.

The [independent file](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/Defs.lean)
requires a strict root without repetition and CRC-free V2 pages.
The delegated readers retain their existing acceptance policies.
[`Chunk.Wire.frames`, `File.readGroups` and `File.readAll_eos`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/Thms.lean)
bind both offsets, exact original frames, ordered batches and collected
rows. `readAll_first_error` retains only complete earlier groups.
The source reads every leaf. This profile excludes dictionary-free
Snappy and makes no IPC admission claim.

`File.layout_iff` adds independent codec-0 declaration coverage and
expanded sizes, required expanded and optional stored group sums, and
pairwise separation of local page spans. Snappy already checks its
local declarations. EOS alone does not imply the stronger layout.
The [238-byte kernel example](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/Examples.lean)
proves both layout and EOS for two unchanged PyArrow chunks under a
strict footer. The same leaf switches from a Snappy dictionary to
uncompressed dictionary-free PLAIN. Changing the second codec to 2
prevents a PLAIN read.

### Bounded Snappy PLAIN INT32 chunks

Pinned [V2 fields 4–7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L765-L779)
leave levels raw and default the compression flag to true.
[ColumnMetaData](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L943)
declares the used encodings and both header-inclusive totals.

[FlatScan.Snappy.V2.ColumnWire](../../../Silmaril/Formats/Parquet/FlatScan/Snappy/V2/Defs.lean)
binds a positive span to the absolute data offset, with no dictionary or
index offset. Its CRC-free Compact frames cover the span exactly.
Required and optional masks determine which slots consume four PLAIN
bytes. Only the value suffix can use raw Snappy. Explicit false selects
the unchanged suffix. The witness uses the existing page, scalar and
row limits. Empty spans are outside this profile.

[scanColumnSnappy_wire](../../../Silmaril/Formats/Parquet/FlatScan/Snappy/V2/Thms.lean)
proves exact ordered readback by the existing scanner. That scanner
restricts declarations to PLAIN and RLE but can accept missing RLE
and an incorrect expanded total. A separate
[bounded wrapper](../../../Silmaril/Formats/Parquet/FlatScan/Snappy/V2/Checked/Defs.lean)
checks V2 PLAIN, both chunk caps, the expanded sum and used tags
before calling the original scanner. It frames the interval twice and
decodes once. The stored sum follows from exact span coverage.
PLAIN is required for every frame, RLE for nonempty levels.
`scanColumn_accounted` gives local accounting on success.
`scanColumn_ok_iff` characterizes admission and slots on witnessed bytes.

The [kernel example](../../../Silmaril/Formats/Parquet/FlatScan/Snappy/V2/Examples.lean)
uses two original PyArrow 26.0.1 pages at [4,39) and [39,77), with
one null each, a compressed then a raw suffix, and totals of 73 stored
and 92 expanded bytes. The previous per-chunk snapshot source still
refuses codec 1 without a dictionary. Group sums, cross-chunk separation,
source EOS and IPC admission are outside this column theorem.

### Four-branch flat INT32 source

[`Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.readAll`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Source/Defs.lean)
is a separate opt-in entry point. It uses the same checked opener,
indexed snapshot traversal and typed row assembly. The original codec
and dictionary offset select a reader before decoding each leaf.

| Codec | Dictionary absent | Dictionary present |
|---|---|---|
| UNCOMPRESSED | Existing PLAIN scan | Existing dictionary scan |
| SNAPPY | Bounded V2 PLAIN scan | Bounded V2 dictionary scan |

Both Snappy branches require a nonempty CRC-free span and cap the
stored and expanded byte totals including headers. The dictionary
offset selects the dictionary or PLAIN page and scalar limits. Raw V2
levels remain outside the flag-selected value suffix. There is no retry.
Other codecs retain the previous refusal. `Codec.readAll` still refuses
Snappy without a dictionary.

[Independent file evidence](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Defs.lean)
binds the strict footer, schema, absolute offsets, original frames and
ordered slots at each group and leaf position.
[`File.readAll_eos`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Thms.lean)
proves one complete batch per group and the exact collected table.
`readAll_prior_eos` accepts the previous three-branch witnesses unchanged.
`decodeGroup_first_error` propagates the first failed column after
independently witnessed earlier columns. `readAll_first_error` retains
exactly the completed groups before a failed read.

`File.layout_iff` separately requires codec-0 used tags and expanded
sizes, required expanded and optional stored group totals, and pairwise
separation of half-open chunk spans. EOS alone does not imply them.
The [146-byte strict kernel example](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Examples.lean)
checks EOS, layout, the previous missing-dictionary refusal and a
one-byte expanded-cap shortfall on the same input. This source reads
all leaves and makes no IPC admission claim.

### Four-branch INT32 IPC

The separately imported
[`Codec.WithPlain.Ipc.convert`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Source/Defs.lean)
opens the original bytes once and materializes every indexed group.
It keeps the ordered physical declaration alongside the logical rows
and sends one record per group to the checked recursive V5 writer.
Every output field is signed INT32 with its original name and nullability.
A source error produces no IPC stream, even if earlier groups succeeded.

[`convert_complete`](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Thms.lean)
derives source EOS, exact packed output and native readback through EOS
from the independent file, source limits and
[numeric output bounds](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Defs.lean).
The page masks imply required presence in all four branches. The
descriptor, group count, row counts, every ordered slot and the
flattened table agree. The writer limits field count, depth, batch
count and metadata size. Row, slot and body caps apply per record.
Signed widths are explicit. `wire_length` gives the total stream
size, including all envelopes and EOS.

The bridge does not require or assert `File.LocalLayout`. Its
equivalence to `File.LayoutRead` remains a separate theorem. Neither
source nor IPC success certifies codec-0 expanded totals, group totals
or cross-chunk separation. The previous converter and defaults are
unchanged.

The [kernel regression](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Examples.lean)
uses the unchanged 146-byte strict file, recovers its 12 rows from
a 384-byte IPC stream and refuses a zero-batch cap.

#### Checked projection after reading

The opt-in [projected converter](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Projection/Source/Defs.lean)
takes the same schema-dependent `Scan.Projection` as the logical Arrow
Events scan. Each index is a `Fin` of the original width. It selects
both the physical declaration and the typed cell. Repeated and reordered
positions retain their names, requiredness and nulls. The empty selection
retains every row. All original leaves are read before projection. A
failure in an omitted leaf still prevents emission.

The [projection laws](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Projection/Thms.lean)
give the exact bytes and native typed events from the independent file,
source limits and [writer bounds](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Writer/Defs.lean)
on the selected positions. Repetitions count toward field, metadata,
slot and body limits. At width zero, depth, slots and body may all be
zero. Batch, row and metadata limits still apply. Identity reproduces
the original converter, including errors. File layout remains separate.

`projected_source` scans the Parquet events with the constant true
predicate. `arrow_projection` identifies each selected declaration and
batch with Arrow's positional projection. `convert_complete` recovers
those observations from IPC, one batch per original group through EOS.
The two adapters use different cell types. After embedding INT32 cells
and erasing Arrow's typing proofs, ordered batch equality implies equal
flattened rows. Collection alone loses the cuts, including empty batches.
The [kernel examples](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Projection/Examples.lean)
select the nullable leaf twice and select no fields from the same
strict 12-row file.

#### Filtering before projection

The opt-in [filtered converter](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Filter/Source/Defs.lean)
applies the existing `Scan.Predicate` to the full typed row. Only
`some true` retains a row. The predicate may use fields absent from
the output. The original source limits apply to all groups and leaves.
A failed group yields no IPC, even if the predicate would keep nothing.
The logical scan retains the filtered complete prefix and the source error.

The [scan and IPC laws](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Filter/Thms.lean)
preserve the requested declarations, including requiredness. Each
original group produces exactly one batch at the same ordinal with its
surviving rows in order. `empty_at` gives a zero-row batch when no row
matches. `convert_complete` derives the exact packed stream and native
typed events through EOS. Flattening yields the scan of the independent
ordered table but loses the group boundaries.

`bounds_iff` reduces the sufficient writer bounds to numeric checks on
the fields and group lengths. Row, slot and padded body sizes use the
retained counts. Schema, record metadata and batch limits still apply
to empty results. `bounds_retained` proves that bounds for the same
projection before filtering also suffice. File layout remains separate.
The [kernel examples](../../../Silmaril/Formats/Parquet/Snapshot/FlatInt32Dictionary/V2/Codec/WithPlain/Ipc/Filter/Examples.lean)
filter on the omitted nullable leaf and retain two zero-width rows.
An unknown predicate retains the declared leaf with one empty batch.

## Flat V2 byte stream split fixed-length byte arrays

For [FIXED_LEN_BYTE_ARRAY](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L528-L537),
the leaf's `type_length` gives the byte width W throughout the file.
[Tag 9](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L367-L383)
concatenates W lanes without padding.
[DataPageHeaderV2](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L752-L781)
counts null slots in `num_values`. With N = `num_values − num_nulls`,
byte j of present cell i is at offset j × N + i in the W × N byte
suffix following the raw levels. Each page restarts this indexing.

The [independent profile](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Fixed/Defs.lean)
uses flat required or optional leaves, CRC-free V2 frames and codec 0.
`Leaf` matches physical type, arity, repetition and the declared width.
The native selector requires 0 < W < 2³¹. The caller also bounds header
bytes, page count, body and level sizes, width and present values.
[`readPage_wire` and `readChunk_wire`](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Fixed/Thms.lean)
derive native Compact framing, exact span consumption and ordered page
decodes without a successful-read premise. `FrameSlots.extent` binds the
mask counts and lane extent. `cell_width` and `unique` give the exact
width and unique nullable sequence of opaque cells. A missing or invalid
width fails selection. A width above the scalar cap fails even if N = 0.
Footer binding, whole-file EOS, layout, IPC and logical interpretations
such as DECIMAL remain separate.

The [kernel examples](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Fixed/Examples.lean)
cover unchanged width-3 PyArrow pages with arbitrary following bytes.
The optional and required pages each have four present cells. The all-null
page has five nulls and no value bytes. Synthetic zero-slot pages have
no level or value bytes. Correctly framed 11- and 13-byte suffixes fail
as truncated or padded where 12 bytes are required. An 11-byte scalar
cap on the intact suffix fails the byte limit. Separate PyArrow execution
comparisons covered widths 1, 7 and 17 over five pages in three groups.

### Fixed-byte footer binding

Parquet 2.14.0 assigns [physical code 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L40)
to FIXED_LEN_BYTE_ARRAY. [SchemaElement](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L528-L537)
stores the signed i32 byte length and repetition in separate fields.
[ColumnMetaData](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L940)
carries the physical type, path, encodings, codec, counts, sizes and offsets.
The native reader supports code 7. The earlier flat proof catalog omits
it and its leaf wire rule requires field 2 to be absent.

The separate [fixed footer witness](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Fixed/Defs.lean)
covers local plaintext files with distinct flat leaf names. Each leaf has
its own required or optional repetition and width 0 < W < 2³¹.
Strict evidence requires the root repetition to be absent, as specified.
Compatible evidence also allows explicit REQUIRED. Neither admits
OPTIONAL or REPEATED roots. Neither interprets logical annotations.

[`Source.open_bind`](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Fixed/Thms.lean)
derives snapshot opening, ordered group lookup and positional binding
from the original Compact bytes and independent validation conditions.
The binder checks name, physical type and repetition. The selector gets
W from the retained leaf at schema index i + 1. `Source.same_position`
and `width_at` establish uniqueness at that index. `Source.split_at`
pairs the leaf with group column i and its positive stored interval
between the leading magic and footer. The separate `Split` premises
require codec 0, tag 9, only tags 3 and 9, no dictionary or index page
offset, and a value count equal to the group row count. Footer admission
alone does not establish these premises, page contents, aggregate
totals, separation, ordered EOS or IPC.

The [kernel examples](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Fixed/Examples.lean)
bind both three-row groups in an unchanged 253-byte PyArrow file and
exclude its explicit REQUIRED root from the strict grammar. A synthetic
second-page edit leaves that binding intact. A separate synthetic schema
checks the width pair (3, 7). Execution comparisons with PyArrow covered
both orders of optional width 3 and required width 7 across cuts [6, 6, 2].
A test traversal kept the first group and refused the changed second
page as truncated. The ordered proof below composes this footer
witness with `V2Fixed.readChunk_wire`.

### Ordered byte stream split fixed-byte files

The opt-in [ordered reader](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitFixed/Defs.lean)
requires the complete positional schema. Each field carries its own
name, repetition and byte width. The flat binder matches name, code 7
and repetition. The adapter checks the original ordinal and compares
the retained leaf's signed length with the requested width before
reading any group. This comparison also applies to files with no groups.
The strict and compatible footer witnesses above remain distinct.

[`File.chunk_at` and `File.read_columns`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitFixed/Thms.lean)
connect each group column's path, count and stored interval to its
original Compact frame chain. The codec-0 V2 profile allows only tags
3 and 9, requires tag 9 and excludes dictionary and index page offsets.
The independent witness additionally requires tag 3 when a frame has
nonzero definition bytes. The native tag gate alone does not enforce
this implication. Each CRC-free frame supplies a raw mask and exactly
W unpadded lanes over present cells. Limits cover footer and Compact
parsing, framing, declared stored and expanded chunk bytes, page bytes,
rows and cells per group. The page byte cap also bounds W on all-null pages.

`File.readAll_eos` derives the exact ordered batches and their flattened
table from these witnesses without assuming successful parsing or reads.
`File.required`, `File.cell_width` and `File.counts` preserve required
presence, per-position width and original row counts. A zero-row group
with admitted nonempty chunk spans still produces a batch. Only the
flattened table loses that distinction from no groups. The result does
not certify layout totals or disjointness, logical annotations or IPC.

The [kernel replay](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitFixed/Examples.lean)
uses the unchanged 253-byte file above with cuts [3, 3]. A two-cell
group cap fails before any batch. In the synthetic later corruption
the second frame and mask are valid, but three present cells need
nine lane bytes and only six remain. The stream retains exactly the
first batch and terminates with truncation at header offset 36.
Separate execution comparisons with PyArrow used both orders of
optional width 3 and required width 7 over ten pages and cuts [6, 6, 2].
A synthetic failure in the second leaf of group 1 emitted no partial
batch even though its first leaf decoded.

### Byte stream split fixed-byte file layout

The separate [layout check](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitFixed/Layout/Defs.lean)
binds the full positional schema before projecting names and repetition
for the shared footer arithmetic. On independently witnessed files,
[`File.geometry_layout_iff` and `File.layout_iff`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitFixed/Layout/Thms.lean)
identify the extra metadata comparisons and the executable check with
a certificate over the original frames. `File.layout_eos` combines
the certificate with ordered readback for either root grammar.

[ColumnMetaData fields 6 and 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L912-L930)
include the page headers. For codec 0 both actual sizes equal the sum
of Compact header bytes through STOP, raw definition bytes and W bytes
per present cell. `Layout.page_parts` recovers the original mask and
unpadded lanes. `Layout.covered` derives used-tag inclusion from the
independent chunk. Every positive span has a tag-9 page. Positive
optional slot counts need RLE tag 3 even when all slots are null and
the lanes are empty. Required slots have no definition bytes.
Zero-slot chains contribute headers only.

[`Layout.group_totals`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitFixed/Layout/Thms.lean)
sums once per column ordinal i, using the signed `type_length` of
schema element i + 1 inside the sum. [RowGroup fields 2 and 6](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1072)
give the required expanded and optional stored totals. The
[format glossary](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md#L72-L85)
specifies contiguity within a chunk. Pairwise half-open separation
between the leading magic and footer is an additional local-file
restriction. It permits touching spans, gaps and either physical order.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitFixed/Layout/Examples.lean)
certify the unchanged two-group file. Each chunk occupies 24 + 2 + 3 × 2
= 32 bytes. [Synthetic edits](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Fixed/Totals/Thms.lean)
at byte 197 or 203 change one second-group total to 31. Each preserves
exact EOS and fails layout. Conversely, the truncated lanes above pass
the footer check but preclude a file witness under either root grammar
at the example schema and limits. Separate execution comparisons in both
leaf orders included a group with 52 bytes for an all-null width-3 leaf
and 90 bytes for a required width-7 leaf. Logical semantics and IPC
remain separate.

### Arrow FixedSizeBinary schema and column buffers

Arrow 26.0.1 assigns [type union tag 15](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L465)
to [FixedSizeBinary](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L209-L212).
Each FixedSizeBinary [field](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L519-L539)
has no children and carries its own signed 32-bit `byteWidth` in the
type table. The opt-in profile requires positive widths and excludes
dictionaries. The existing `Arrow.FieldType` and
`RecursiveSchema.Binary.Kind` have no fixed-size binary case.

The [checked V5 schema](../../../Silmaril/Formats/Arrow/MetadataWriter/FixedSizeBinarySchema/Thms.lean)
uses the shared field and schema builders. `emit_schema_iff` gives
exact admission by widths, field count and metadata size. `bind_schema`
recovers the ordered names, nullability, widths and continuation offset
from an original header window, also when followed by other messages.

The [primitive layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L354-L375)
uses [validity and data](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1176).
An Arrow column reserves W × rows data bytes, including W bytes for
each null. Parquet split lanes carry only present cells.
The [column laws](../../../Silmaril/Formats/Arrow/Writer/FixedSizeBinary/Thms.lean)
gate required presence, cell lengths, rows and padded bytes per column.
`packed` identifies both unpadded descriptors in the aligned body.
`read_slot_of_windows` recovers the original opaque bytes in order.
The writer emits an explicit bitmap and zeros for null slots.
`masked` allows arbitrary bytes there. `short_slot` rejects missing
physical bytes even at a null. There is no offsets buffer.

[Kernel examples](../../../Silmaril/Formats/Arrow/MetadataWriter/FixedSizeBinarySchema/Examples.lean)
cover widths 3, 7 and 513, invalid widths, nulls and short limits.

#### One checked V5 FixedSizeBinary record

The pinned [FieldNode](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L34-L43)
counts rows and nulls. The [RecordBatch](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L86-L103)
orders nodes and buffers by schema traversal. For childless fields,
[`ordinal`](../../../Silmaril/Formats/Arrow/Writer/FixedSizeBinary/Record/Thms.lean)
binds field i to node i, validity descriptor 2i and values descriptor 2i+1.
The latter covers the field's own width times the row count. An omitted
bitmap means all present and retains a zero-length descriptor. This
little-endian, uncompressed profile requires adjacent eight-byte-padded
extents consuming the whole body. Masked slots and padding may contain
arbitrary octets.

`emit_record_iff` characterizes canonical emission by typed column
shape, matching declarations, row and field bounds, and per-message
metadata and body limits. `read_frame_at` uses independent body octets
and an aligned original window with the shared writer's metadata
spelling. Numeric bounds discharge the premises of
`MetadataWriter.readMessage_record_of_serialize` and
`StreamWriter.emitFrame_exact`. The native read recovers
the ordered cells and exact continuation. `first_record` binds the
preceding schema. `zero_record` retains every node and both descriptors
per field with a zero-byte body. An end marker cannot supply a record.

The [record examples](../../../Silmaril/Formats/Arrow/Writer/FixedSizeBinary/Record/Examples.lean)
also replay two unchanged 224-byte PyArrow frames with widths 3 and 5,
both orders, nonzero masked data and an omitted required bitmap.
These are concrete kernel checks of another metadata spelling.
Synthetic controls change counts, descriptors, the continuation marker,
field declarations and byte caps. Separate PyArrow execution compared
both writers by position, including widths 3 and 7 over three batches.

#### Checked V5 FixedSizeBinary streams

The [pinned streaming format](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1505-L1507)
allows the writer to close the stream or send the modern end marker.
This finite little-endian, uncompressed profile requires the eight-byte
marker at the final frame boundary with no suffix. The
[stream laws](../../../Silmaril/Formats/Arrow/Writer/FixedSizeBinary/Stream/Thms.lean)
use the shared schema and record metadata spelling. `at_record` ties
each cursor to an original frame window and the ordered schema.
`Record.ordinal` then identifies each field's node, descriptors and
width. `after_prefix`, `terminal` and `truncated` distinguish an exact
end from a duplicate marker, trailing bytes or incomplete input.

`emit_iff` characterizes admission and `roundtrip` recovers the exact
schema, records and continuations. `observations` preserves all cuts.
Each zero-row batch still costs its envelope and metadata. `extent`
counts the schema, every framed record and EOS. `read_limits` bounds
batches, total rows, field count times total rows and serialized bytes
on any successful read. These limits are separate from the per-message
caps. The reader checks cumulative rows and cells after decoding each
record. No peak allocation bound is proved.

[Kernel examples](../../../Silmaril/Formats/Arrow/Writer/FixedSizeBinary/Stream/Examples.lean)
replay both unchanged 808-byte PyArrow streams with widths 3 and 5 and
cuts [2, 0, 2]. The canonical streams require 912 bytes. Synthetic
controls cover short budgets, a truncated masked slot in the last
record, missing and malformed EOS, and repeated empty batches. Separate
two-way PyArrow execution includes widths 3 and 7 in both orders.

#### Physical fixed-byte Parquet to IPC

The opt-in [bridge](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitFixed/Ipc/Thms.lean)
uses the original flat, CRC-free codec-0 V2 tag-9 file witness.
The strict footer requires root repetition to be absent. The compatible
grammar also permits explicit REQUIRED. Both use the same source reader.
Neither grammar admits OPTIONAL or REPEATED roots. The bridge needs no
layout certificate and makes no claim about logical annotations.

`position` and `slots` bind each ordered name, requiredness, width
and opaque cell to its original leaf. `admission` derives the target
shape from the independent footer, frames and masks. `convert_iff`
reduces canonical IPC emission to numeric target limits computed from
those declarations and footer cuts. Stored page bytes and source caps
are separate. The Arrow body reserves full strides even on all-null
leaves. Per-message metadata and padded body limits are distinct from
aggregate batch, row, cell and serialized-byte caps.

`file_readback` recovers the canonical little-endian, uncompressed V5
stream through exact EOS. `group_at` gives each record's continuation.
Every original group contributes one record, even at zero rows.
`read_error` preserves the source error for every target budget and
precludes a successful byte result after any completed prefix. These
are return-value guarantees with no publication or peak-memory claim.

[Kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitFixed/Ipc/Examples.lean)
convert the unchanged 253-byte PyArrow input with cuts [3, 3] to
512 bytes and cover short caps and a corrupted second mask. Separate
local kernel replays use nullable widths 3 and 2 in both orders and
an all-null leaf. PyArrow execution also checks required width 7 with
optional width 3 over cuts [6, 6, 2], and synthetic omitted-root
files with no groups or one empty group.

## Flat V2 byte stream split INT32

The [Parquet 2.14.0 tag-9 rule](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L367-L383)
scatters each [four-byte little-endian INT32](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L61)
across four consecutive lanes without padding. The
[V2 header](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L752-L781)
counts nulls among slots. With N = num_values − num_nulls, byte j
of present value i is at offset j × N + i in the value section.
Raw RLE definition levels precede that section.

The [independent signed witness](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int32/Defs.lean)
uses the shared four-lane arrangement of UInt32 words and the original
definition mask. The [page and chunk laws](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int32/Thms.lean)
apply to a childless physical INT32 leaf and a supplied flat layout.
`decode_signed` relates the native INT32 arm to bit reinterpretation of
the four-byte transposition. `bits_roundtrip` preserves every signed
value without floating-point arithmetic. `FrameSlots.extent` gives
equal stored and expanded body sizes of definition bytes plus 4 × N.
Required pages have no definitions or nulls. `readPage_wire` and
`readChunk_wire` derive actual framing, exact span consumption and
ordered nullable slots from the original Compact frames. Lanes restart
on each page. Flat, CRC-free codec-0 admission and the header, page,
level, slot, width and scalar byte limits restrict this native profile.

The [kernel examples](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int32/Examples.lean)
cover unchanged PyArrow 26.0.1 page bytes with arbitrary trailing
bytes. Optional [4, 46) and required [4, 44) include both signed
extrema, −19088743 and zero. The five nulls at [4, 30) use no lane
bytes. A 15-byte cap refuses the original 16-byte suffix. Synthetic
15- and 17-byte suffixes retain valid Compact framing and the original
mask but return `truncated` and `trailingBytes`, respectively.
A separate execution comparison with PyArrow covered four pages
across two groups. The V2 PLAIN policy is unchanged.

### Ordered byte stream split INT32 files

The [opt-in source](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt32/Defs.lean)
requires the complete positional schema. It binds each distinct leaf name
to [physical INT32 code 1](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L32-L41)
and its required or optional layout. The default independent footer
witness `Int32MetadataWire` [omits root repetition](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L535-L537).
Compatibility evidence also permits explicit REQUIRED. Both use
`FlatInt32Valid` and the same snapshot reader.

[File.chunk_at and File.read_columns](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt32/Thms.lean)
bind the original paths, types, offsets and counts to the independent
page chains at each group and leaf ordinal. Each chunk declares tag 9
and permits only tag 3 as an extra encoding. The codec is 0. Dictionary
and index page offsets are absent. The frames fill the positive stored
span from the data offset up to at most the footer start. Both declared
chunk sizes, each page, rows per column and cells per group have limits.

`File.readAll_eos` derives all original batches and the flattened table.
`File.counts` and `File.required` give the footer row counts and presence
of every required slot. `File.empty` distinguishes no groups from a
zero-row group. EOS alone gives no check of tag 3 inclusion for used
levels, expanded or group byte totals, or pairwise separation. Logical
annotations, layout certification and IPC remain separate.

The [kernel evidence](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt32/Examples.lean)
covers an unchanged 255-byte PyArrow 26.0.1 file with explicit REQUIRED
root and cuts [3, 3]. A cap of two cells fails at group 0. Synthetic
edits at bytes 48 and 63 make the second header and mask agree on
three present slots with only eight lane bytes. The source retains group
0 and reports truncation at header 38. A separate execution comparison
with PyArrow covered an unchanged 706-byte, ten-page file with required
and optional leaves and cuts [6, 6, 1].

### Byte stream split INT32 file layout

On independently witnessed files, [File.geometry_layout_iff](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt32/Layout/Thms.lean)
equates footer geometry with a certificate over the original page chains.
`File.layout_iff` shows that [Layout.check](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt32/Layout/Defs.lean)
decides this certificate after opening and binding, without decoding pages.
`File.layout_eos` combines the certificate with exact ordered readback.
These laws apply separately to strict evidence with omitted root repetition
and compatibility evidence allowing an explicit REQUIRED root.

At each original group and leaf ordinal, `Layout.column_extent` binds
the signed slots to the page chain. `Layout.column_totals` equates both
[column sizes](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L912-L930)
to Compact headers through STOP plus raw definition bytes plus four bytes
per present word. `Layout.page_parts` identifies the mask and the four
unpadded lanes. Required slots have no definition bytes. Nonempty optional
columns use RLE tag 3 even when all slots are null and the lanes are empty.
Zero-slot chains contribute headers only. The positive-span profile requires
tag 9 even then. Neither required nor zero-slot columns need tag 3.
With no groups there are no spans or totals to check.

[RowGroup fields 2 and 6](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1055-L1072)
give the required expanded and optional stored totals. Each present total
equals the corresponding sum over original frames. The [format glossary](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md#L72-L85)
specifies contiguity within a chunk. Pairwise separation of half-open
spans between the opening magic and footer is an additional local profile
condition. Touching, gaps and reversed physical order are allowed.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt32/Layout/Examples.lean)
certify the unchanged PyArrow file. Each chunk occupies 24 + 2 + 4 × 2 = 34 bytes.
Synthetic edits at byte 199 or 205 reduce group 1's expanded or stored
total to 33. Each preserves exact EOS and fails layout. The short lanes
described above pass the footer check but fail decoding and exclude file
evidence under either root grammar for the given schema and limits.
Logical annotations, compression and IPC remain separate.

### Byte stream split INT32 to Arrow IPC V5

The [opt-in adapter](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt32/Ipc/Defs.lean)
maps each original leaf to the signed INT32 arm of the mixed
[writer](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Writer/Thms.lean).
An identity projection preserves every position, name and nullable flag.
Arrow’s [Int table](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90d/format/Schema.fbs#L159-L162)
has bit width 32 and the signed flag set. The mixed
[`emit_groups` and `read_groups` laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Plain/Binary/Readback/Thms.lean)
apply to aligned columns independently of their Parquet encoding.

[`Ipc.convert_file`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt32/Ipc/Thms.lean)
derives exact checked emission, serialized length and native readback
through the last EOS envelope from the original file witness and
numeric bounds. Required-slot presence follows from the original masks.
`batch_column` identifies signed values and nulls by ordinal. Each
group produces one record, even with zero rows. Flattening preserves
ordered rows but loses the cuts. A source error after complete groups
returns no IPC bytes. The law applies separately to strict and
compatible root witnesses and needs no layout certificate.

`preflight_iff` checks the batch count, total rows, total cells and
predicted stream length, including every envelope and EOS.
`convert_checked` bounds the actual returned byte length as well.
Schema and per-record field, depth, metadata, row, slot and body limits
apply separately. Each field has a padded bitmap and a separately
padded values buffer with four bytes per slot, including nulls.
These bounds make no claim about peak allocation.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt32/Ipc/Examples.lean)
map the unchanged 255-byte PyArrow file to 536 IPC bytes with cuts
[3, 3]. Lowering any exact aggregate cap by one fails. Synthetic
writer inputs take 168 bytes for no groups and 328 for one empty
group. The later lane corruption returns only the error. Both false
group totals preserve conversion. In a separate execution comparison,
PyArrow recovered both leaves of the unchanged 706-byte file from
1,040 IPC bytes with cuts [6, 6, 1].

## Flat V2 byte stream split INT64

The [Parquet 2.14.0 tag-9 rule](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L367-L383)
covers INT32, INT64, FLOAT, DOUBLE and FIXED_LEN_BYTE_ARRAY. Each
[physical INT64](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L61-L62)
occupies eight little-endian bytes. For N present values, byte j of
value i occupies suffix offset j × N + i. The eight lanes have no
padding. The [V2 slot count](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L752-L781)
includes nulls. Raw definition levels precede the lanes.

The [independent witness](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Defs.lean)
reuses the unsigned eight-byte lane relation and flat tag-9 sections.
The [page laws](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Thms.lean)
apply to CRC-free codec-0 V2 frames. `decode_signed` relates the
native INT64 arm to unsigned word transposition by bit reinterpretation.
`FrameSlots.extent` gives equal stored and expanded body sizes of
definition bytes plus 8 × (num_values − num_nulls). Required pages
have no definition bytes or nulls. `readPage_wire` and `readChunk_wire`
derive original Compact reads, exact span coverage and ordered
nullable signed slots with a fresh lane count on each page.
The caller supplies a childless INT64 leaf and the flat layout.
Header lookahead, page count, page and level bytes, slot count, scalar
width, present count and suffix byte caps are native profile limits.

The [kernel examples](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Examples.lean)
cover unchanged PyArrow 26.0.1 pages with arbitrary following bytes.
The optional [4, 62) and required [4, 60) pages include both signed
extrema. Five nulls at [4, 30) need no value bytes. Synthetic short
and padded suffixes of 31 and 33 bytes, and a required page with four
missing words, pass framing with adjusted sizes but fail scalar
decoding. A 31-byte budget refuses the original 32-byte suffix.

The [native selector](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/Defs.lean)
also admits positive bounded fixed widths. The shared
`ByteStreamSplit.decodeWords_ok_iff` and `ByteStreamSplitPage.decode_ok_iff`
laws support [independent fixed-byte page and chunk admission](#flat-v2-byte-stream-split-fixed-length-byte-arrays).
The [timestamp laws](../../../Silmaril/Formats/Parquet/Timestamp/Leaf/ByteStreamSplit/Thms.lean)
`decodePage_wire` and `readGroup_wire` start from successful reads.
Logical timestamp interpretation remains separate.

### LZ4_RAW byte stream split INT64 pages

[Codec 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L670-L678)
uses the [LZ4 block format](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#L97-L101)
with [no extra Parquet framing or padding](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#L34-L38).
Deprecated [codec 5](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#L78-L87)
uses separate Hadoop framing. [DataPageHeaderV2](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L742-L779)
leaves the levels raw. Field 7 true or absent selects compression of the suffix.
False preserves the suffix byte for byte.

For flat CRC-free V2 pages, [`readPage_wire` and `readChunk_wire`](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Lz4Raw/Thms.lean)
derive native framing and signed nullable slots from independent Compact
frames, masks and [tag-9 lanes](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L367-L383).
Compressed suffixes supply `Compression.Lz4Raw.Wire` for the entire block
and `Denotes none []` from empty history. `FrameSlots.extent` counts the
definition prefix once in each body size. The stored body adds the encoded
suffix length. The expanded body adds eight bytes per present value in
eight unpadded lanes. The two byte caps apply independently, alongside
framing, level and scalar limits. The chain ends at the supplied span stop.
The caller supplies the INT64 leaf and required or optional layout. Footer
binding, file EOS, layout totals, IPC and logical annotations are separate.

[Kernel examples](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Lz4Raw/Examples.lean)
cover unchanged PyArrow 26.0.1 compressed and raw required/optional pages
and an all-null raw page at offset 4 with arbitrary trailing bytes. The
14-byte block expands to 32 bytes including both signed extrema. Synthetic
controls omit field 7, select false with equalized sizes, move a match beyond
its history or reduce one body cap. Separate execution checks compare
multi-page chunks and exercise valid blocks expanding one lane byte short
or long.

### Ordered LZ4_RAW byte stream split INT64 files

The [opt-in source](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Lz4Raw/Defs.lean)
uses the existing physical INT64 binder and bounded V2 callback.
The strict Compact grammar follows the pinned [omission of root repetition](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L526-L548).
Compatibility also admits explicit REQUIRED. Neither grammar admits an
OPTIONAL or REPEATED root.

[`Origin.opened` and `File.chunk_at`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Lz4Raw/Thms.lean)
bind each positional name and repetition to the original
[group and column ordinal](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1061).
The [column metadata](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L945)
must match physical code 2 and the group row count, declare tag 9 and
list only tags 9 and 3. `wrong_codec` rejects every codec except 7
after association and the row cap, even for raw pages. Each local
chunk starts at its data offset, has positive stored size and ends
at or before the footer. Dictionary and index pages are excluded.

`File.readAll_eos` derives signed nullable slots and every cut from
the original footer and CRC-free frames covering those spans. An
admitted zero-row group retains a batch and needs a positive span
per leaf. No groups yield no batches. Stored and expanded body caps
each include the raw definitions. Level and scalar limits derive
from the common page and row caps. Framing, chunk and group limits
are separate from the file byte, group, row and cell caps in
`File.budgets`. `Origin.prefix_error` takes independent earlier
groups and an indexed failure of the next group on the matched
snapshot. It retains exactly the completed batches. Layout totals,
span separation, IPC and logical interpretation remain separate.

[Kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Lz4Raw/Examples.lean)
cover the unchanged 269-byte PyArrow 26.0.1 file with both flags,
signed extrema and cuts `[5, 3]`. A synthetic null count and mask
in the second frame require three words from two. Only the first
batch survives. Separate execution checks cover both orders of
required and optional leaves, swapped paths, codecs 0 and 5, a
damaged later block, short caps and synthetic empty and absent groups.

### LZ4_RAW byte stream split INT64 file layout

[Pinned page sizes](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L830-L838)
exclude the Compact header. [Column totals](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L930)
include it. [RowGroup](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1072)
requires the expanded total in field 2. The stored total in field 6,
if present, must agree with the sum over original columns.

[The separate certificate](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Lz4Raw/Layout/Defs.lean)
uses the same header and footer comparisons as the Snappy profile.
[`Origin.layout_iff`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Lz4Raw/Layout/Thms.lean)
requires independent codec-7 Compact chains with flat CRC-free V2
tag-9 headers, exact slot counts and no dictionary or index pages.
Either root grammar supplies the original positional footer. The
comparison alone does not identify the codec or validate the payload.

At each ordinal the contiguous span determines the stored total.
Both tallies count each header and raw definition prefix once.
The stored tally uses the original suffix length and the expanded
tally uses its declared length. False flags require equal lengths.
The footer must advertise tag 9 and, when definition bytes occur,
RLE tag 3. This check allows surplus declarations.

`Origin.totals_and_separation` gives the group totals and pairwise
separation of [local](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L991-L1010)
half-open chunk spans within and across groups. Each starts at the
data offset after the magic and ends by the footer. This profile
requires positive spans even at zero rows. Touching, gaps and
reverse order are allowed. Auxiliary indexes and bloom filters
are outside this comparison. Absent groups contribute no spans.

Only separate slot evidence in `File.column_values` identifies
expanded suffixes with eight bytes per present word. The
[kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Lz4Raw/Layout/Examples.lean)
certify the unchanged mixed-flag writer file. Reducing either
second-group total by one preserves exact EOS but fails layout.
A synthetic second mask requiring three words from two retains
the layout certificate but fails decoding after one complete group.

### LZ4_RAW byte stream split INT64 to Arrow IPC V5

The [opt-in converter](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Lz4Raw/Ipc/Defs.lean)
requires an explicit layout mode. Both modes first require source EOS.
`.requireLayout` then checks the [original file layout](#lz4_raw-byte-stream-split-int64-file-layout)
before target preflight. Given independent original footer and frame
chains, `Ipc.layout_required` proves that a successful return in this
mode entails `Origin.LocalLayout`. `.valuesOnly` skips that comparison
and makes no layout claim.

[`Ipc.convert_file`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Lz4Raw/Ipc/Thms.lean)
uses independent [codec-7 file evidence](#ordered-lz4_raw-byte-stream-split-int64-files)
for the strict omitted-root grammar or its explicit REQUIRED-root
extension. Source admission, the selected layout condition and numeric
target bounds suffice. The [signed Int64 writer](#byte-stream-split-int64-to-arrow-ipc-v5)
preserves each field's position, name, requiredness and nullable
signed slots. Native IPC readback retains every group cut and ends
with the eight-byte EOS at EOF. No groups yield only schema and EOS.
An admitted zero-row group needs a positive span per leaf and yields
an empty record. The bridge assigns no timestamp or other logical meaning.

Source frame, stored and expanded body, chunk, group and aggregate
budgets are separate from IPC limits. Given source and mode admission
and schema and per-record bounds, `Ipc.aggregate_iff` characterizes
success by the batch, total row, total cell and serialized byte caps.
The byte count includes schema, records and EOS. `Ipc.prefix_error`
takes independent earlier groups and an indexed failure of the next
group on the bound snapshot. Only completed groups survive in the
source trace. Conversion returns the source error without IPC bytes
in either mode, for any target budget. This describes the return value
and gives no peak allocation or streaming publication guarantee.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Lz4Raw/Ipc/Examples.lean)
give 568 IPC bytes with cuts `[5, 3]` for the unchanged 269-byte
mixed-flag PyArrow source in both modes. Synthetic short caps and a
later mask error prevent conversion. False group totals are refused
in `.requireLayout` and preserve IPC in `.valuesOnly`. Separate
PyArrow cross-reads cover both orders of required and optional leaves.

### ZSTD byte stream split INT64 pages

The pin specifies [no extra Parquet wrapping or padding](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#L34-L38)
for [ZSTD](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#L89-L95).
[V2 field 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L742-L779)
selects compression of the suffix when true or omitted. False selects
the raw suffix. The levels remain uncompressed.
[Tag 9](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L367-L383)
uses eight unpadded lanes for physical INT64, one byte per present value
in each lane.

The [separate callback](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Zstd/Defs.lean)
uses `FlatColumn.Zstd.prepareFor 9`. The default payload dispatcher
is unchanged. [`header_complete` and `frame_complete`](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Zstd/Thms.lean)
derive header acceptance with the original remainder and bounded
decoding from `Compression.Zstd.Format.Admitted`. The profile admits
one dictionary-free standard frame with raw, RLE or compressed blocks,
the RFC Huffman tree limits and an exact optional checksum trailer.
The declared content size must agree when present. `payload_iff`
uses the actual suffix output size, per-block command cap, window cap
and both byte caps. An unspecified existential budget in
`PageBody.Expands` alone does not establish these bounds.

`readPage_wire` and `readChunk_wire` take independent CRC-free
Compact frames, required or optional flat masks and signed lane
evidence. `FrameSlots.extent` counts the original definitions once
in each body size. The chunk chain ends at the supplied span boundary.
The caller supplies the physical leaf and repetition. Footer binding,
file EOS, layout totals, IPC and logical interpretation remain separate.

The [kernel examples](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Zstd/Examples.lean)
use unchanged PyArrow 26.0.1 compressed, raw and all-null pages.
The 23-byte ZSTD frame expands to 32 bytes. The concrete compressed
block is checked by kernel reduction and block soundness. Omitted and
flipped flags and short size, window and command caps are synthetic
controls.

### Ordered ZSTD byte stream split INT64 files

The [opt-in source](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Zstd/Defs.lean)
uses the same physical INT64 binder and V2-only policy as the Snappy profile.
In the pinned [schema](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L526-L548)
the root omits repetition. The strict witness follows this rule. The
compatible witness additionally admits the explicit REQUIRED root.
Neither admits OPTIONAL or REPEATED roots.

[`Origin.opened` and `File.chunk_at`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Zstd/Thms.lean)
bind each flat required or optional leaf at its original
[group and column ordinal](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1061).
The [chunk metadata](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L945)
must match the name, physical code 2, codec 6 and group row count,
declare tag 9 and list only tags 9 or 3. The local stored span starts
at the data offset and ends by the footer. Dictionary and index pages
are excluded. Each CRC-free frame supplies the original mask and
signed values under the page and suffix rules above.

`File.readAll_eos` derives exact batches and their flattened rows from
original footer and frame evidence. An admitted zero-row group retains
its cut and needs a positive span per leaf. Absent groups emit no batches.
The stored and expanded body caps include raw definitions. Window and
per-block command limits apply to compressed suffixes. Header, page count,
column and group limits are separate from the file byte, group, row and
cell caps in `File.budgets`. `Origin.prefix_error` derives exactly the
earlier batches given their wire witnesses and an indexed next-group error.
Layout totals, span separation, IPC and timestamp semantics remain separate.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Zstd/Examples.lean)
cover the unchanged 278-byte PyArrow 26.0.1 file with cuts `[5, 3]`,
both suffix flags and both signed extrema. A synthetic second-page
mask and null count require three words from two. Framing still succeeds
and only the first batch survives.

### ZSTD byte stream split INT64 file layout

The pinned [page sizes](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L830-L838)
exclude the Compact header. [Column fields 6 and 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L941)
include it. [RowGroup field 2](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1073)
is the required expanded total. Field 6 constrains the stored total only when present.

[The additional check](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Zstd/Layout/Defs.lean)
uses the shared frame comparisons and snapshot and framing limits.
[`Origin.layout_iff`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Zstd/Layout/Thms.lean)
takes either root grammar and independent CRC-free, dictionary-free
codec-6 tag-9 chains. Each column's stored total follows from its
contiguous span. The check compares the declared expanded total with
the original headers and expanded body sizes. Both sums count each
header and raw definition prefix once. False flags have equal suffix
lengths. The footer must advertise tag 9 and, when definitions occupy
bytes, RLE tag 3. This comparison does not exclude surplus declarations.

The certificate sums columns in footer order and separates half-open
[local](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L991-L1010)
chunk spans within and across groups. Each starts at its data offset
after the leading magic and ends by the footer. Positive spans, even
at zero rows, and disjointness are profile restrictions. Touching,
gaps and reverse physical order are allowed. Auxiliary indexes and bloom
filters are outside this separation check. No groups means no spans.

Only with separate slot evidence does `File.column_values` identify
the expanded suffixes with eight bytes per present word.
[Kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Zstd/Layout/Examples.lean)
certify the unchanged mixed-flag writer file. Synthetic edits to either
group total fail layout and preserve EOS. A later mask edit passes
layout but fails decoding. Layout requires no ZSTD expansion, ordered
read or aggregate source budget. IPC and logical semantics remain separate.

### ZSTD byte stream split INT64 to Arrow IPC V5

The [opt-in converter](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Zstd/Ipc/Defs.lean)
passes complete codec-6 groups to the [checked signed Int64 writer](#byte-stream-split-int64-to-arrow-ipc-v5).
[`Ipc.convert_file`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Zstd/Ipc/Thms.lean)
uses original footer, frame and slot evidence under either the strict
omitted-root grammar or its explicit REQUIRED-root extension.
Names, requiredness, signed values and nulls retain their positions.
Native readback yields one batch per original group and an eight-byte
EOS ending at EOF. No groups emit no records. An admitted zero-row
group still needs positive source spans and emits an empty record.

Source framing, body sizes, ZSTD window and per-block command limits
and aggregate source budgets are separate from output limits.
Given independent source admission and the schema and per-record
metadata, body, field, depth, row and slot bounds, `Ipc.aggregate_iff`
characterizes success by the batch, total row, total cell and serialized
byte caps. The byte count includes the schema, all records and EOS.
`Ipc.prefix_error` derives the completed source prefix from its witnesses
and an indexed next-group error. Conversion returns only that error for
every target budget. This return-value property makes no claim about
peak allocation or streaming publication. Layout is optional. Logical
timestamp interpretation remains separate.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Zstd/Ipc/Examples.lean)
use the unchanged 278-byte mixed-flag PyArrow file. Its 568-byte signed
stream retains cuts [5, 3]. Synthetic short caps and a later mask error
prevent conversion. Either false group total preserves the exact IPC.

### Snappy byte stream split INT64 pages

The pin specifies [tag 9 and Snappy codec 1](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L640-L672).
[V2](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L742-L779)
keeps levels raw. True or omitted field 7 selects Snappy on the value
suffix. False selects the stored bytes directly. Both
[page sizes](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L830-L838)
exclude the Compact header.

For the bounded flat CRC-free profile, [Sections and FrameSlots](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Snappy/Defs.lean)
bind the raw definition mask, flag-selected `PageBody.Expands` and
`V2Int64.Lanes` on present words. [FrameSlots.extent](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Snappy/Thms.lean)
counts the definitions once in each size. The expanded suffix is exactly
8 × (num_values − num_nulls) bytes. `readChunk_wire` derives Compact
framing through the span end and each page’s ordered signed slots, with
separate stored, expanded, level and scalar caps. The caller supplies
the childless INT64 leaf, layout and span. The ordered source below
binds those inputs at every original footer ordinal.

[Kernel witnesses](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Int64/Snappy/Examples.lean)
cover unchanged PyArrow 26.0.1 required [4, 42) and optional [4, 44)
pages. A 14-byte Snappy block expands to 32 bytes including both signed
extrema. False-flag raw pages reuse the codec-0 byte witnesses above,
including the all-null page. Synthetic omission preserves the slots.
Synthetic false with equalized page sizes passes framing and fails on
short lanes. Either one-byte body cap deficit fails before expansion.

### Ordered Snappy byte stream split INT64 files

The [opt-in source](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Snappy/Defs.lean)
uses `V2Int64.bindLeaves`, `FlatColumn.readColumnFor .snappy` and
the existing physical INT64 callback. The strict Compact grammar omits
root repetition. The compatible grammar also admits explicit REQUIRED.
Both use the same checked snapshot. The flat schema names every original
required or optional leaf in order. Local plaintext chunks declare codec
1 and tag 9, allow only RLE (3) as an extra tag and have no dictionary
or index page offset.

[File.chunk_at and File.read_columns](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Snappy/Thms.lean)
bind each path, physical type, count and positive data span to the exact
source frames. The chain and CRC absence discharge the native checksum
gate. Stored and expanded page caps apply separately alongside the
common column limits. `File.readAll_eos`, `File.counts` and `File.budgets`
derive every original batch and bound file bytes, groups, rows and cells.
`File.empty` distinguishes no groups from zero-row batches. Even at
zero rows each leaf needs a positive local span. Layout is checked
separately below. The signed IPC adapter is opt-in. Logical annotations remain outside this profile.

The [kernel example](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Snappy/Examples.lean)
uses an unchanged 269-byte PyArrow 26.0.1 file with explicit REQUIRED
root, cuts [5, 3], and compressed then raw value suffixes. Synthetic
changes to the second null count and mask leave only two words for
three present slots. The error at byte 44 retains only the first batch.
A short aggregate budget fails before traversal.

### Snappy byte stream split INT64 file layout

The pin counts original page headers in both
[ColumnMetaData sizes](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L930).
[RowGroup field 2](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1072)
requires the expanded total. Field 6 constrains the stored total only
when present. The [additional check](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Snappy/Layout/Defs.lean)
reads Compact headers and skips payloads. It compares both column
sums, group sums and used tags. Local half-open spans must be pairwise
separate across all positions. Touching, gaps and either physical order
are allowed.

[Layout.certificate_iff](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Snappy/Layout/Thms.lean)
needs only the width and independent original chains. On source
witnesses `File.geometry_layout_iff` holds for each root grammar.
`Layout.column_totals` charges every header and raw definition byte
once per tally. The stored tally adds the encoded suffix. The expanded
tally adds eight bytes per present word. False selects identical suffixes.
All-null optional pages still use RLE (3) but have no expanded lanes.
Zero-slot chunks require positive spans and use tag 9. A stored Snappy
preamble can contribute bytes even then. Absent groups have no spans.

The [kernel controls](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Snappy/Layout/Examples.lean)
reuse the unchanged two-group file. Shortening either second-group total
preserves exact EOS and fails layout. The malformed second-page lanes
pass even the original-frame certificate. Payload correctness and
aggregate source admission are separate inputs to `File.layout_eos`.

### Snappy byte stream split INT64 to Arrow IPC V5

The [opt-in adapter](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Snappy/Ipc/Defs.lean)
passes complete codec-1 groups to the [same bounded signed Int64 emitter](#byte-stream-split-int64-to-arrow-ipc-v5)
as codec 0. [`Ipc.convert_file`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Snappy/Ipc/Thms.lean)
applies separately to the strict omitted-root grammar and the compatible
grammar allowing explicit REQUIRED. It takes original footer and frame
evidence, source budget admission and numeric output bounds on the
footer group sizes. Layout certification is optional.

The original masks supply required-slot presence. `schema_position` and
`batch_column` retain positional names, nullability and nullable signed
words. Native readback preserves every group cut and ends at the final
eight-byte EOS. Flattened ordered rows forget the cuts. `no_groups` and
`one_empty` distinguish no records from a zero-row record, whose source
leaves still require positive spans. No timestamp interpretation follows.

`convert_checked` bounds batches, total rows, total cells and actual
serialized bytes including schema and EOS. Per-message metadata, body,
field, depth, row and slot limits apply separately. A late source
failure returns only the source error even when earlier groups completed.
These are return-value guarantees. Peak allocation and streaming
publication are outside their scope.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Snappy/Ipc/Examples.lean)
reuse the unchanged mixed-flag file. Its 568-byte stream retains cuts
[5, 3], signed extrema and nulls. Each short aggregate limit is tested
independently. The short second suffix prevents conversion for every
output budget. Either false group total preserves conversion.

### Ordered byte stream split INT64 files

The [opt-in source](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Defs.lean)
reuses the physical [INT64 code 2](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L32-L41)
catalog and the positional binder from `Ordered.V2Int64`. Its own policy
selects V2 tag 9. The schema lists every original leaf by distinct name
and required or optional layout. Strict Compact evidence
[omits root repetition](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L535-L537).
Compatibility evidence also permits explicit REQUIRED. Both use the
existing snapshot reader.

[File.chunk_at and File.read_columns](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Thms.lean)
derive the original positional path, type, checked bindings and column
reads. Each codec-0 chunk declares tag 9, allows only RLE (3) as an extra
tag and has no dictionary or index page offset. Its page chain fills the
positive stored span from the data offset to at most the footer start.
Each declared chunk size is capped. Page and row bounds apply per
column, and the cell bound applies per group. `File.readAll_eos`
recovers the exact batches and their flattened rows. `File.counts`,
`File.required` and `File.empty` relate them to the footer counts,
required slots and absence of groups. EOS does not establish that tag 3
is declared when raw levels are used, that expanded and group byte
totals match the frames, or that different chunks are disjoint.
The optional IPC adapter below consumes complete source events.

The [kernel witness](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Examples.lean)
covers the unchanged 271-byte PyArrow 26.0.1 file with explicit REQUIRED
root and two three-row groups. Both signed extrema occur in group 0.
A two-cell cap fails there. A synthetic mutation at bytes 56 and 71
leaves group 1 framed but requests three present words from 16 bytes.
The reader retains group 0 and reports truncation at header offset 46.
A separate execution comparison with PyArrow covered an unchanged
792-byte file with two leaves, ten pages and group sizes 6, 6 and 1.

### Byte stream split INT64 file layout

For either root witness, [File.geometry_layout_iff](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Layout/Thms.lean)
equates additional footer conditions with accounting and separation of
the original page chains. Given independent file evidence,
`File.layout_iff` relates this certificate to the separate
[Layout.check](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Layout/Defs.lean).
The check opens and binds the file and compares footer declarations
and spans. It does not decode any page. `File.layout_eos` derives
both layout and exact EOS from file evidence and geometry.

The [column sizes](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L912-L930)
include page headers. At each original group and leaf ordinal,
`Layout.column_extent` identifies the page-local slots.
`Layout.column_totals` equates both declared sizes to Compact headers
through STOP plus raw definitions plus eight bytes per present slot.
`Layout.page_parts` gives the original mask and eight unpadded lanes.
The positive span requires a tag-9 page even for zero slots. A
nonempty optional column uses RLE tag 3 even if all slots are null
and the lanes are empty. Required columns have no definition bytes.
Zero-slot chains contribute only headers. Neither case requires tag 3.
With no groups the certificate is vacuous.

[RowGroup fields 2 and 6](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1055-L1072)
give the required expanded and optional stored totals. Each present
total must equal the corresponding sum over original frames.
The [format glossary](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/README.md#L72-L85)
guarantees contiguity within a chunk. Pairwise separation of half-open
spans in the local data section is an extra profile condition.
Touching, gaps and reverse physical order are allowed.

In the [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Layout/Examples.lean),
each original chunk occupies 24 + 2 + 8 × 2 = 42 bytes. Synthetic edits
at byte 215 or 221 report 41 expanded or stored bytes in group 1.
Either change preserves the exact EOS stream and violates layout.
Conversely, the short lanes pass the footer check and exclude both
file witnesses for the given schema and limits. Timestamp semantics,
compression and IPC remain outside this certificate.

### Byte stream split INT64 to Arrow IPC V5

The [opt-in adapter](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Ipc/Defs.lean)
uses the existing [signed INT64 writer and record laws](#signed-int64-to-checked-arrow-ipc-v5).
Each positional field has the original name and nullability and uses
Arrow’s [Int table](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90d/format/Schema.fbs#L159-L162)
with bit width 64 and the signed flag set. Slots use the signed INT64
arm directly. DOUBLE and logical timestamp interpretation are separate.

For strict or compatible original file evidence,
[`Ipc.convert_file`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Ipc/Thms.lean)
derives successful conversion, exact serialized length and native
readback through the final EOS envelope. The bound uses footer group
sizes. Required-slot presence follows from the original masks.
`schema_position` and `batch_column` give the declarations and
nullable signed values by ordinal. One record corresponds to each
group. Flattening preserves row order but forgets cuts, including
empty records. A source read error returns no IPC even after complete
groups. Layout certification is independent.

`preflight_iff` counts batches, total rows, total cells and the
serialized size of the schema, records and EOS. `convert_checked`
bounds these counts and the actual returned byte length. Schema and
per-record metadata, body, field, depth, row and slot limits still
apply. These budgets do not bound peak allocation.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2SplitInt64/Ipc/Examples.lean)
map the unchanged 271-byte file to 552 bytes with cuts [3, 3],
signed extrema and nulls. Each aggregate cap shortened by one fails.
Synthetic writer inputs under the same schema take 168 bytes for no
groups and 328 for one empty group. The later lane corruption returns
only the source error. Both false group totals leave conversion
unchanged. A separate PyArrow execution comparison recovered both
leaves of the unchanged 792-byte file from 1,136 IPC bytes with cuts
[6, 6, 1].

## Flat V2 byte stream split DOUBLE

The pinned [tag-9 rule](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L367-L383)
scatters each [little-endian IEEE DOUBLE](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L64-L65)
across eight concatenated streams without padding. The
[V2 header](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L752-L781)
counts nulls among slots and keeps raw RLE levels outside the value section.
For N present words, byte j of word i occurs at suffix offset j × N + i.
The [Lanes relation](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Double/Defs.lean)
requires exactly 8 × N bytes and the shared indexed lane order, independently
of reader limits.

The [DOUBLE laws](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Double/Thms.lean)
cover flat, CRC-free, codec-0 pages. `readPage_wire` derives Compact framing,
tag-9 preparation and native decoding at the original cursor.
`FrameSlots.extent` equates both body sizes to definition bytes plus
8 × (num_values − num_nulls). Required pages have no definitions or nulls.
Optional nulls consume no lane bytes. `readChunk_wire` preserves each
page's ordered slots and gives their total count. Bounds cover header
lookahead, page count, stored and expanded sizes, definition bytes,
slot count, scalar width, present count and suffix length. The caller
supplies the flat layout and a childless DOUBLE leaf. The file theorem
below derives these inputs from the original footer.

The [kernel examples](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Double/Examples.lean)
cover unchanged PyArrow 26.0.1 pages at [4, 62) (optional) and [4, 60)
(required) with arbitrary following bytes. Both recover signed zeros and
distinct signaling and quiet NaN payloads as UInt64 without floating-point
arithmetic. A 31-byte scalar cap refuses the 32-byte suffix. Synthetic
31- and 33-byte suffixes with revised Compact sizes pass framing and
return `truncated` and `trailingBytes` respectively.

### Ordered byte stream split DOUBLE files

The [flat footer catalog](../../../Silmaril/Formats/Parquet/Footer/FlatType/Defs.lean)
includes [DOUBLE code 5](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L32-L41).
The [opt-in source and file witness](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Defs.lean)
use a nonempty schema of distinct required or optional DOUBLE leaves.
Strict Compact evidence [omits root repetition](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L535-L537).
Compatibility evidence also permits explicit REQUIRED. Both use the
same snapshot reader.

[File.read_columns](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Thms.lean)
derives snapshot opening, original leaf and ordinal binding, and native
column reads from the footer and page witnesses over the same bytes.
Each chunk declares tag 9, permits only 3 as an additional tag, uses
codec 0 and has no dictionary or index page offset. The frame chain fills
the declared stored interval before the footer. Both declared chunk sizes
must fit the local cap. Each group's rows times the schema width must fit
the cell cap. `File.readAll_eos` preserves every group cut, null and
UInt64 word. Collection flattens the same rows. `File.counts` matches
the footer row counts and `File.required` rules out nulls at required
positions. A zero-row group still requires nonempty chunk intervals
and yields one empty batch. An absent group yields none.

The [kernel file example](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Examples.lean)
covers an unchanged 271-byte PyArrow 26.0.1 file with an explicit
REQUIRED root, cuts [3, 3], both signed zeros and two NaN payloads.
The strict witness excludes these bytes. Two cells per group fail.
A synthetic edit at offsets 56 and 71 makes the second header and
mask agree on three present values with only 16 lane bytes. Framing
succeeds. The stream retains the first group and reports `truncated`
at header 46.

### Byte stream split DOUBLE file layout

For either root grammar, [File.geometry_layout_iff](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Layout/Thms.lean)
equates independent footer geometry with accounting and separation of the
original frames. `File.layout_iff` ties this certificate to the separate
[footer check](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Layout/Defs.lean)
on files with independent page and footer witnesses. `File.layout_eos`
gives both the certificate and exact ordered readback from this evidence
and geometry. A passing footer check alone gives no page admission.

The [column size fields](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L912-L930)
include page headers. At each original ordinal, `Layout.column_extent`
recovers the page-local slots and the size of the complete chain.
Stored and expanded frame bytes equal Compact header bytes through STOP
plus raw definition bytes plus eight bytes per present word.
`Layout.column_accounting` relates declared tags to actual use.
The positive interval requires at least one tag-9 page. Positive
optional slot counts require RLE tag 3 even when all words are null.
Required columns have no definitions. Zero-slot chains contribute only
headers. Neither case requires tag 3. This checks inclusion of used
tags within the source policy, without imposing list order or uniqueness.

The [row-group fields](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1055-L1072)
require the expanded total and constrain the stored total when present.
The certificate checks both against frame sums. Pairwise separation of
local half-open chunks, including across groups, is an additional
profile restriction. Touching endpoints, gaps and either physical order
are permitted. Every complete page lies before the footer.

In the [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Layout/Examples.lean)
each original chunk occupies 24 + 2 + 8 × 2 = 42 bytes. Two synthetic
one-byte edits shorten either the second expanded group total (offset
215) or its stored total (221). Each preserves the full bit-exact EOS
stream and fails layout. Conversely, the malformed second-page lanes
pass the footer check and admit no file witness for this schema and
limits. Arrow IPC, compression and other tag-9 types remain separate.

### Arrow DOUBLE records for original groups

Arrow 26.0.1 assigns [FloatingPoint union tag 3](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L455)
and [DOUBLE precision 2](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L164-L168).
The ordinary flat and recursive schema readers lack DOUBLE. The
[opt-in V5 binding](../../../Silmaril/Formats/Arrow/MetadataWriter/Float64Schema/Thms.lean)
checks both codes and little endianness. An absent precision defaults
to HALF and fails. The binding preserves every field name and nullable
flag in order.

[RecordBatch](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L86-L100)
describes nodes and buffers in schema order. After binding DOUBLE, the
[record adapter](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Ipc/Record/Defs.lean)
reuses the signed INT64 planner, serializer and reader for the
[fixed-width layout](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L320-L374).
For each field it emits a validity bitmap and eight little-endian
bytes per slot. Null slots carry a zero placeholder and a clear bit.
Buffer lengths exclude [alignment padding](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1227-L1243).
Reinterpreting the carrier as UInt64 restores every bit. Neither
side evaluates a floating-point value or uses an integer wire schema.

The [record laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Ipc/Record/Thms.lean)
give aligned buffer positions, exact pieces and native readback at
an aligned cursor. `file_group` derives required-slot presence from
either independent root profile and proves source EOS and checked
emission of **one original group** through [IPC EOS](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1470-L1496).
The numeric premises bound field count, depth, rows, slots, both
metadata lengths and padded body size, including signed wire ranges,
and allow at least one batch. `wire_length` counts both envelopes
and EOS. The adapter checks readback before returning bytes and
requires exactly one record. Parquet layout is independent.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Ipc/Record/Examples.lean)
apply the bridge separately to both events of the unchanged 271-byte
compatible file. Each stream is 336 bytes with EOS at 328. The words
include signed zeros and signaling and quiet NaN payloads. Synthetic
controls reject SINGLE and a 31-byte budget for the 32-byte body.
A zero-row record and three rows with no fields both round-trip.
The latter is an IPC shape outside the nonempty Parquet schema
profile.

### Ordered DOUBLE IPC

The [opt-in converter](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Ipc/Defs.lean)
waits for source EOS. It binds the DOUBLE header, serializes each
group under the matching declarations, appends modern EOS and
compares complete native readback before returning bytes.

The [stream laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Ipc/Thms.lean)
apply to the strict omitted-root witness and the compatibility witness
that also allows explicit REQUIRED. `convert_file` derives success
from independent source bytes and numeric bounds on the schema and
original footer counts. `native_groups` gives the exact terminal
ordinal and byte offset of the recursive reader. `position` recovers
each original column, including nulls and raw UInt64 payloads.
Flattening the batches gives the ordered table but discards the cuts.
With no groups there is only a schema and EOS. A zero-row group
still adds one record envelope and its metadata.

`preflight_iff` checks the batch count, sum of row counts, width
times that sum and complete serialized length. The latter includes
schema metadata, record metadata, padded bodies, every envelope and
EOS. `convert_checked` bounds the actual bytes returned. These
aggregate limits are separate from per-message metadata and body
caps and per-record row and slot limits. They do not bound peak
allocation. `read_error` excludes any IPC output on a source error
after an arbitrary prefix.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Double/Ipc/Examples.lean)
convert the unchanged 271-byte compatible file to 528 IPC bytes
with cuts [3, 3]. Lowering any of the four aggregate caps by one
refuses conversion. The synthetic second-page edits at 56 and 71
preserve the first source batch but return only an error. Either
shortened group total at 215 or 221 fails layout and leaves the
conversion result unchanged. Layout remains independent. This bridge
does not cover compressed pages, other encodings or mixed types.

## Flat V2 byte stream split FLOAT

The pinned [BYTE_STREAM_SPLIT rule](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L367-L383)
allows FLOAT, DOUBLE, INT32, INT64 and FIXED_LEN_BYTE_ARRAY. Tag 9
concatenates one lane per byte of a physical word without padding.
The [scalar decoder](../../../Silmaril/Formats/Parquet/ByteStreamSplit/Thms.lean)
supports all five kinds. `decodeWords_ok_iff` characterizes the
bounded transpose. The [page characterization](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/Thms.lean)
uses successful page preparation and scalar decoding.
The [single optional FLOAT group law](../../../Silmaril/Formats/Parquet/FloatByteStreamSplit/Thms.lean)
derives wire facts from a successful group read.

The [independent FLOAT laws](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Float/Thms.lean)
derive preparation and decoding for flat, CRC-free codec-0 V2 pages.
Raw definition bytes precede the four lanes. For N present slots,
byte j of present word i is at suffix offset j × N + i. Lane numbering
restarts on each page. Nulls contribute no lane bytes. Required
pages have no definitions or nulls. `FrameSlots.extent` gives equal
stored and expanded body sizes of definition bytes plus 4 × N.
`decode_wire` recovers ordered optional UInt32 words, including
signed zeros and NaN payloads. No floating-point conversion is used.

`readChunk_wire` binds these pages to original Compact headers and
contiguous payloads. At a checked optional FLOAT binding, `column`
derives the existing flat column read using `MixedBooleanFloat.decodeFloat`.
It requires the original group and leaf positions, matching name and
type, a childless leaf, valid data interval, equal slot and row counts,
tag 9 with only 3 also permitted, and no dictionary or index offset.
The [witness](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Float/Defs.lean)
bounds framing, both declared chunk sizes, page and definition bytes,
slots, scalar count and width. It does not certify aggregate totals,
used-level declarations or separation.

The [kernel example](../../../Silmaril/Formats/Parquet/ByteStreamSplitPage/V2Float/Examples.lean)
covers the unchanged PyArrow 26.0.1 chunk at [4, 46) for any file
suffix. Its five slots have four present words. Synthetic padding
adds one zero byte and increases both header sizes. Framing and
budgets admit the change, but the page returns `trailingBytes`.
`wrong_extent` also gives `truncated` for a short suffix.

### Ordered byte stream split FLOAT files

The [flat footer catalog](../../../Silmaril/Formats/Parquet/Footer/FlatType/Defs.lean)
includes [physical FLOAT code 4](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L32-L41).
The [opt-in source](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Float/Defs.lean)
requires tag 9 on every original data page, V2, codec 0 and no CRC.
The independent file witness uses a nonempty schema of distinct
flat FLOAT leaves, the original Compact footer, local bounds and
ordered frame chains at every group and column position. The strict
witness [omits root repetition](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L535-L538).
The compatible witness also admits explicit REQUIRED. Both use
the same snapshot reader. The V2-only policy uses the existing
optional callback and a required callback with no definition levels.

The [file laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Float/Thms.lean)
derive snapshot opening, ordinal binding and native column reads.
Each group's row count times the schema width must fit the cell
limit. `File.readAll_eos` preserves the schema, null masks, raw
UInt32 words and one batch per group. Collection flattens the same
rows. `File.counts` recovers the footer cuts and total row count.
A zero-row group still needs valid chunk intervals and framing.
It yields one batch, while an absent group yields none.
Aggregate layout, compression, other physical types and Arrow IPC
remain outside this result.

The [kernel file example](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Float/Examples.lean)
covers an unchanged 255-byte PyArrow 26.0.1 file with two three-row
groups, signed zeros, distinct NaN payloads and an explicit REQUIRED
root. Two cells per group are insufficient. A synthetic change to
bytes 48 and 63 aligns the second header and mask on three present
slots but leaves only two words. Framing succeeds. The stream
retains only the first group and reports `truncated` at header 38.

### Byte stream split FLOAT file layout

For either root grammar, the [layout laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Float/Layout/Thms.lean)
equate `File.Geometry`, a separate `Layout.check` of the bound footer
and `File.LocalLayout` over the original frames. The equivalence
requires the independent file witness. `File.layout_eos` combines
the certificate with exact batch cuts, row counts and ordered reads.

[ColumnMetaData fields 2, 6 and 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L930)
cover used encodings and header-inclusive byte totals.
`Layout.column_extent` recovers the page split at each original group
and leaf. Stored and expanded extents count each Compact header,
raw definitions and four unpadded bytes per present word. The data
span fixes the stored total. The extra check compares the expanded
declaration and requires coverage of tag 9 and any [V2 RLE levels](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L740-L774).
Positive optional slot counts require tag 3 even when all lanes
are empty. Required slots have no level bytes. A zero-row chunk
still has at least one tag-9 header and no body bytes. With no
groups there are no totals or spans to compare.

[RowGroup fields 2 and 6](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1075)
give the required expanded and optional stored sums. The
[local certificate](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Float/Layout/Defs.lean)
also imposes pairwise separation within [4, footer start).
Half-open spans may touch or occur in either order with gaps.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Float/Layout/Examples.lean)
certify both touching 34-byte chunks of the unchanged 255-byte file.
Each counts 24 header bytes, two definition bytes and eight lane bytes.
A synthetic edit at byte 205 declares 33 stored bytes for the second
group. Ordered EOS is bit-exact but layout fails. Conversely the
short-lane example passes the extra footer check and fails decoding.

### Arrow SINGLE records for FLOAT words

The pinned Arrow 26.0.1 [type union](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L450-L455)
assigns FloatingPoint tag 3. [Precision](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Schema.fbs#L164-L168)
is a short with SINGLE code 1. The ordinary flat and recursive IPC
schema catalogs lack this type. The [opt-in binding](../../../Silmaril/Formats/Arrow/MetadataWriter/Float32Schema/Defs.lean)
checks these two codes on every field of a little-endian V5 schema.
Omitted precision defaults to HALF and fails. Field names, positions
and nullability survive schema readback.

The [record laws](../../../Silmaril/Formats/Arrow/MetadataWriter/Float32Schema/Thms.lean)
reuse the INT32 physical carrier under that binding. The
[RecordBatch](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/format/Message.fbs#L86-L100)
carries nodes and buffers in schema order. Here each
[fixed-size field](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L320-L374)
has a validity bitmap and four little-endian bytes per slot. An
unset bit marks a null with a zero placeholder. Integer bit
reinterpretation preserves all UInt32 words without floating-point
arithmetic. Descriptor lengths exclude [alignment padding](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1227-L1243).

`emit_record` takes exact field agreement, equal lengths, required-slot
presence and numeric bounds. `read_record_at` gives the native batch
loop's continuation and exact slot rows. `one_record` derives the
binding, both checked writes and native readback through [EOS](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1470-L1496)
for one record, including zero rows. The [synthetic kernel inputs](../../../Silmaril/Formats/Arrow/MetadataWriter/Float32Schema/Examples.lean)
pair the optional words above with a required column containing a
signaling NaN.

### Ordered FLOAT IPC

The [opt-in converter](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Float/Ipc/Defs.lean)
waits for complete source EOS. It writes the checked SINGLE schema
and one checked record per original group, then compares native
readback with the original positional rows and cuts.
The [file theorem](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Float/Ipc/Thms.lean)
`convert_file` derives exact emission and readback from independent
flat CRC-free codec-0 tag-9 FLOAT evidence and numeric bounds on
the schema and footer row counts. It covers strict and compatible
root evidence separately. The Parquet layout certificate is optional.

`position` recovers each declared name, nullability and ordered
column. `native_groups` follows the original frame boundaries to
the terminal EOS. Flattening gives the source table but loses the
cuts. With no groups only the schema and EOS are written. A
zero-row group adds an eight-byte envelope and 104 + 48 × width
metadata bytes, with an empty body.

`preflight_iff` checks cumulative batch, row and cell counts and
the full IPC length, including framing, padding and EOS. Metadata
and body budgets apply per message. The local byte cap bounds
serialized output length. It does not bound peak allocation or
source materialization. `convert_checked` proves that any returned
bytes imply source EOS, exact checked readback and cumulative
budget compliance. `read_error` returns only the source error even
when the ordered reader retains earlier complete groups.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Float/Ipc/Examples.lean)
convert the unchanged 255-byte PyArrow file to 512 bytes. They
recover both three-row cuts, signed zeros, NaN payloads and nulls.
One fewer byte, batch, row or cell fails. The synthetic short-lane
input returns no IPC at any budget. The layout-only corruption
leaves conversion unchanged.

## Flat V2 delta byte arrays

The pinned [DELTA_BYTE_ARRAY rule](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L345-L364)
stores delta-packed prefix lengths followed by delta-packed suffix
lengths and the concatenated suffix bytes. The existing scalar and
page decoders support tag 7 for BYTE_ARRAY. The
[scalar law](../../../Silmaril/Formats/Parquet/DeltaByteArray/Wire/Thms.lean)
characterizes acceptance by two independently valid INT32 streams,
exact suffix assembly and bounded reconstruction. A nonempty trailing
payload fails even when all byte caps admit it. Prefixes must fit the
previous present value. Each reconstructed length is below 2³¹ and
within the per-value and remaining per-page budgets.

The [page and column laws](../../../Silmaril/Formats/Parquet/DeltaPage/V2Bytes/Thms.lean)
cover flat required or optional, CRC-free V2 data with codec 0.
Raw definition bytes precede the scalar slice. Each page starts with
an empty predecessor. Nulls consume neither stream and leave that
predecessor unchanged. A present empty value consumes a pair and
resets the predecessor. Values are opaque bytes.

At a checked snapshot's bound BYTE_ARRAY ordinal, `column` derives
`FlatColumn.readColumn` and `ColumnWireWith` from the original
Compact chain, independent page slots, local metadata and limits.
The opt-in policy requires tag 7, allows tag 3 and excludes other
declarations and dictionary/index page offsets. It caps both chunk
sizes and consumes the stored span. Used-level declarations, aggregate
expanded size, group totals and cross-chunk separation require the
additional layout conditions below. Compressed pages and
the pinned FIXED_LEN_BYTE_ARRAY arm are outside this profile.

The [kernel example](../../../Silmaril/Formats/Parquet/DeltaPage/V2Bytes/Examples.lean)
covers the unchanged PyArrow 26.0.1 chunk at [4, 70) for any file
suffix. A prefix copies byte 0xff across a null. Changing offset 34
to encode first prefix one preserves framing and gives `nonzeroFirstPrefix`.

The [opt-in file profile](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Bytes/Defs.lean)
covers a nonempty schema of distinct flat BYTE_ARRAY leaves. It
requires independent original footer framing, typed Compact fields,
schema and interval validation, and matching tag-7 chunks at every
group and leaf ordinal. The default witness requires omitted root
repetition. The separate compatible witness uses the existing
[explicit REQUIRED rule](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Compatible/Thms.lean).
Both use the same snapshot, column and group readers.

The [file laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Bytes/Thms.lean)
derive opening, binding, required-slot presence, exact batch cuts,
the signed footer row count, ordered EOS and the flattened table.
Each group's row count times the schema width must fit the cell
budget. A zero-row group still needs nonempty chunk intervals and
admitted frames. It yields one empty batch. An absent group yields
none. The flattened rows alone lose this distinction.

The [whole-file kernel example](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Bytes/Examples.lean)
covers an unmodified 289-byte PyArrow 26.0.1 file with two distinct
three-row groups and an explicit REQUIRED root. A two-cell budget
fails at the first group. A synthetic nonzero prefix at byte 83
preserves only the first complete batch and reports the second
group's page at header offset 53.

### Delta byte array file layout

For either root witness the [layout laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Bytes/Layout/Thms.lean)
equate independent footer geometry, a separate executable footer
check and a certificate over the original page chains.
`File.layout_eos` derives the check, certificate, counts and exact
batched and flattened outcomes from `File.Geometry` and the file witness.

[ColumnMetaData fields 2, 6 and 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L908-L930)
cover used encodings and include page headers in both byte totals.
Each codec-0 frame contributes its Compact header, raw definitions,
packed prefixes, packed suffix lengths and suffix payload once.
Copied predecessor bytes add no wire extent. The original span fixes
the stored total. The extra conditions compare the expanded declaration
with that total and require tag 3 for [V2 RLE levels](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L740-L774)
on positive optional slot counts, including all-null pages.
Required and zero-slot pages use no level bytes. Even a zero-row
chunk has at least one tag-7 page with both stream headers.
With no groups there are no spans or totals to check.

The [certificate](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Bytes/Layout/Defs.lean)
accounts for every frame and slot at the original column ordinal.
[RowGroup fields 2 and 6](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1075)
give the required expanded and optional stored sums. Pairwise
separation of the half-open chunk spans within [4, footer start)
is an additional local-file condition. Touching endpoints, gaps
and either physical order are permitted.

The [kernel controls](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Bytes/Layout/Examples.lean)
use the 289-byte file above. Changing only byte 239 declares 48
stored bytes for the second 49-byte group. The exact event stream
is unchanged and layout fails. Conversely, the malformed prefix
at byte 83 passes the footer check but fails in the second group.
The check alone does not certify page grammar or source admission.

### Delta byte array IPC

The opt-in [Binary bridge](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Bytes/Ipc/Thms.lean)
uses the same checked V5 writer and native reader as the flat PLAIN
bridge. For either root witness, `Ipc.convert_file` derives exact
emission and readback through terminal EOS from the original file
and [numeric bounds](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Bytes/Ipc/Defs.lean).
Each ordinal retains its name, requiredness and opaque octets.
There is one record per footer group. Flattening recovers the
ordered table but loses the cuts. A later source error returns
no IPC bytes. Layout certification is independent of conversion.

Schema metadata, field count, depth and batch count must fit.
Each record must fit row, slot, metadata and padded body limits.
Metadata lengths are below 2³¹, rows and body sizes below 2⁶³.
Each column's reconstructed payload per group must be below 2³¹,
including copied prefix bytes across all pages. `offset_at` gives
the signed Binary offsets. Null and present empty advance by zero
and have distinct validity. `wire_length` counts every frame and
EOS. `zero_record` distinguishes an absent record from a zero-row
record with one padded offset word per field.

The [kernel examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Bytes/Ipc/Examples.lean)
recover two three-row Binary records from 584 IPC bytes for the
unchanged 289-byte PyArrow file. Each body fits exactly 32 bytes.
A 31-byte limit refuses record zero. The synthetic byte-83 prefix
error takes precedence over every writer limit. The synthetic
byte-239 stored-total error leaves conversion unchanged.

## Flat V2 signed delta pages

The pinned [DELTA_BINARY_PACKED rules](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#DELTAENC)
allow INT32 and INT64. The existing decoder reads both. The
[original-wire converse](../../../Silmaril/Formats/Parquet/DeltaBinaryPacked/Complete/Thms.lean)
proves that any bounded `Stream.Valid` reads back from its canonical
wire bytes. Prefix parsing returns the untouched remainder. Exact
parsing rejects trailing bytes. The byte cap includes the remainder.

Block size is a positive multiple of 128. The miniblock count divides
it and each miniblock holds a multiple of 32 deltas. The first value
and block minimum use signed zigzag codes. Active widths fit the
physical type. Even a partial active miniblock occupies its full byte
extent. Its padding bits are unrestricted. Unused final width octets
are present but consume no payload, regardless of their values.
[Signed reconstruction](../../../Silmaril/Formats/Parquet/DeltaBinaryPacked/Thms.lean)
uses the declared minimum and wraps at the physical width. This is a
reader law. It does not certify that the encoder chose the true minimum.

The [V2 witness](../../../Silmaril/Formats/Parquet/DeltaPage/V2Packed/Defs.lean)
covers flat required or optional, CRC-free codec-0 frames. Raw
definition bytes precede the exact tag-5 suffix. Only present slots
count toward the scalar stream. Page sizes, slots, definition bytes,
scalar bytes, values, block geometry and block count are bounded.
The [chunk law](../../../Silmaril/Formats/Parquet/DeltaPage/V2Packed/Thms.lean)
uses the existing Compact header chain to recover all original frames,
their ordered page results and the aggregate slot count. At a bound
footer ordinal, `columnWire` supplies `FlatColumn.ColumnWireWith`.
The INT64 file law below discharges column policy, strict footer
admission and ordered traversal for this slice.

The [kernel example](../../../Silmaril/Formats/Parquet/DeltaPage/V2Packed/Examples.lean)
covers a PyArrow 26.0.1 INT64 chunk at [4, 52) for any file suffix.
Six slots include two nulls. Any first unused width octet preserves
the slots. Changing the active width from 1 to 65 preserves framing
but gives `invalidWidth`.

## Ordered flat INT64 delta files

The [independent file profile](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Defs.lean)
uses the pinned [physical type and metadata fields](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift).
It requires an absent root repetition field, distinct flat INT64 leaves
(type 2), exact paths and required or optional repetition. The supplied
schema covers every original ordinal. Each group's column count and
individual data intervals come from strict footer validation. Each
chunk declares the group's slot count, codec 0 and tag 5. The column
policy permits only tags 5 and 3 and excludes dictionary and index
page offsets. It does not check inclusion of tag 3 for used levels.

The [admission laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Thms.lean)
derive snapshot opening, binding and native column reads from these
bytes. Starting at the data offset, the CRC-free V2 frames consume
the stored chunk extent. Each frame restarts its delta stream after
the raw definition bytes. Footer, frame, column, page, scalar and
group cell limits are explicit. `File.readAll_eos` recovers the
original batches in order and their flattened table. `File.counts`
relates both to the footer row counts. This separately imported source
does not change default dispatch. EOS does not establish expanded
chunk equality, group byte totals, pairwise separation or IPC admission.

The [117-byte example](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Examples.lean)
keeps the PyArrow chunk above and replaces the writer's footer
(explicit required root) with a strict 57-byte footer. A five-row
column limit refuses the six-row group before emitting a batch.

### Independent INT64 delta layout

Given the independent file above, [`File.layout_iff`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Layout/Thms.lean)
equates a separate executable footer check with a
[certificate over the original Compact page chains](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Layout/Defs.lean).
The check alone does not establish the page grammar or source admission.
It does not change the reader or the strict root rule.

[ColumnMetaData fields 2, 6 and 7](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L906-L930)
cover the used encodings and count page headers in both totals.
`Layout.page_parts` counts the raw definition section and the entire
delta wire once. Under codec 0 the two actual page sizes agree.
`Layout.column_accounting` derives the stored sum from the original
extent. The extra check compares the expanded declaration with that sum.
Positive optional slot counts, even when all null, need tag 3 for
[V2 RLE levels](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L740-L774).
Required and zero-slot pages have no level bytes. Every strict chunk
has positive width and at least one page. A zero-slot page still
uses tag 5 and includes a delta stream header. An empty group list
has no spans. Coverage checks inclusion, without imposing tag order
or requiring unused tags.

[RowGroup fields 2 and 6](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L1049-L1075)
give the required expanded and optional stored sums. Pairwise
separation of all half-open chunk spans inside [4, footer start) is
an additional local-file restriction. Touching endpoints, gaps and
either physical order are permitted. The certificate separates every
page extent across distinct chunks, including headers.

The [kernel control](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Layout/Examples.lean)
changes only byte 106 of the strict file. Declaring 47 stored group
bytes for the same 48-byte chunk preserves the entire batch and EOS
but fails layout. `File.layout_eos` combines the two results when
the extra check passes. IPC remains separate.

### Explicit REQUIRED root compatibility

[SchemaElement field 3](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/src/main/thrift/parquet.thrift#L535-L537)
must be absent on the root and present on other nodes under the pin.
The [existing validator](../../../Silmaril/Formats/Parquet/Footer/Validation/Defs.lean)
also admits an explicit REQUIRED root. The separate
[compatible wire grammar](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Compatible/Defs.lean)
adds a group root with exactly three fields, repetition code 0,
name and child count. The code remains in the projected record.
[The root laws](../../../Silmaril/Formats/Parquet/Footer/Metadata/Wire/Compatible/Thms.lean)
exclude OPTIONAL and REPEATED. On a compatible flat schema with
physical leaves, `strict_iff` characterizes the strict wire grammar
by omission of the root repetition field.

[`V2Int64.Compatible.ofStrict_preserves`](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Compatible/Thms.lean)
preserves the original bytes, metadata, ordered batches, table and
layout condition. Both profiles use the same reader, limits, page
witnesses and separate layout check. Compatibility is an interoperability
result outside the pinned root rule when the field is present.

The [original 182-byte PyArrow 26.0.1 file](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Compatible/Examples.lean)
has an independent witness without any footer replacement. The root
occupies [4, 17) relative to the 122-byte footer at [52, 174).
The record retains the creator and group file offset. The Compact
index covers the complete encoding statistics, size statistics and
column orders. Their semantic correctness is outside this profile.
The same six-slot batch reaches EOS, and layout passes separately.
No strict witness at these limits admits these bytes.

### Signed INT64 to checked Arrow IPC V5

The separately imported [INT64 adapter](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Ipc/Defs.lean)
calls the existing recursive writer only at source EOS.
[The source laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Ipc/Thms.lean)
bind both independent file profiles to positional signed INT64 inputs.
Required masks imply presence. Names, requiredness, nulls and one batch per
footer group are retained. A source failure returns no IPC, even after
complete groups. Layout is independent of conversion.

`serialize_schema` and `open_schema` prove exact schema admission and
readback before any well-formed suffix. The field count must fit, depth
must be positive for a nonempty schema, and padded metadata must fit
the byte budget and be below 2³¹. `convert_empty` proves emission
through EOS for a file with no groups. A zero-row group still needs a
record. `readback` proves soundness on successful conversion, both at
the original cuts and after flattening. `agrees_of_exact` discharges
the depth-limited comparison on exact observations.

[The checked record laws](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Ipc/Record/Thms.lean)
derive positional planning, metadata and body framing, and strict
native readback at any aligned cursor containing the frame in a
well-formed stream. For width `w` and group size `n`, each field
uses a validity bitmap of ⌈n/8⌉ bytes, padded to a multiple of
eight, followed by `8n` bytes of little-endian signed words. Null
slots have a zero word and a cleared bit. The
[numeric bounds](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Ipc/Record/Defs.lean)
require the batch count, rows, `w × n` slots, padded body and
`104 + 48w` metadata bytes to fit their respective budgets. Rows
and body size must be below 2⁶³ and metadata below 2³¹.

`Bounds.of_footer` uses the original group counts.
`convert_file` and `convert_strict` prove exact checked emission
and EOS for arbitrary ordered groups within those bounds, without
a writer or reader success premise. `file_observation` gives both
exact cuts and flattened rows. `zero_record` distinguishes an
empty group from its omission by the extra envelope and metadata.
This sufficiency result covers only the independently witnessed flat
codec-0 INT64 delta profile. It does not establish layout or general
Parquet completeness.

[The kernel example](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Ipc/Examples.lean)
proves checked emission and strict readback of 384 IPC bytes from the
unchanged 182-byte PyArrow file. The 117-byte strict file gives the
same result. Reducing the body budget from 56 to 55 bytes refuses
the first record.

[The record examples](../../../Silmaril/Formats/Parquet/WholeFile/Ordered/V2Int64/Ipc/Record/Examples.lean)
derive the exact canonical bytes of that stream from the general
record laws. A second example emits 720 bytes with cuts [0, 2],
a null and both signed extrema. Its nonempty record fits exactly
200 metadata bytes and 48 body bytes. Short metadata, body, field,
row and slot budgets each refuse the record.
