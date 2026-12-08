# Parquet data-page bodies

[`PageBody`](../../Silmaril/Formats/Parquet/PageBody/Defs.lean) relates the
stored body of one Parquet data page to its expanded bytes. It depends only on
the column's footer codec id, the exact stored slice, the page version and the
two declared sizes:

- In a V1 page the whole stored body is codec-covered.
- In a V2 page the repetition and definition level prefix is stored raw. The
  value suffix is codec-covered only when the header's `is_compressed` flag
  (default true) is set.

`Holds` states this. `Expands` gives the codec semantics with no decoder and
no resource limit:

- UNCOMPRESSED is the identity.
- SNAPPY is the raw block grammar and denotation
  [`Snappy.Wire.Decodes`](parquet-raw-snappy.md#independent-grammar-and-denotation).
- LZ4_RAW is the `Lz4Raw.Wire` grammar with `Lz4Raw.Denotes` from empty history.

Other codecs are not specified here, and remain open specification debts:

- `Payload.Decodes` states GZIP through `Gzip.decoder` equality. That is a
  decoder result, not an independent specification.
- ZSTD's `FrameWire` carries resource limits.

Specifying any of these needs an independent grammar or denotation first.
Resource limits are the separate `Fits`.

[`PageBody.Thms`](../../Silmaril/Formats/Parquet/PageBody/Thms.lean) proves:

- `decode_specified_sound`: for every specified codec, a `Payload.decode`
  success is `Expands` at the declared sizes within the limits.
- `decode_specified_iff`: for the `Complete` codecs, UNCOMPRESSED and LZ4_RAW,
  `Payload.decode` succeeds exactly on `Expands` at the declared sizes within
  the limits. The LZ4_RAW case uses `Lz4Raw.decode_complete`. Snappy
  completeness is not yet proved.
- `prepared_v1_holds` and `prepared_v2_holds`: the existing
  `ScalarPage.PreparedWire` evidence yields `Holds` for a specified codec. V1
  also yields the level/value split of the expanded body. V2 also yields the
  raw level prefix and the expanded value bytes.
- `byteArray_decodePage_holds`: the admitted PLAIN BYTE_ARRAY page callback
  supplies `Holds` and `Fits` for its exact framed body under the footer codec.
  This includes Snappy.
- `snappyInt32_decodePage_holds`: the existing Snappy INT32 PLAIN callback
  (`FlatScan.Snappy.decodePage`) supplies `Holds` under codec 1 and `Fits`.

[`Ordered.Codec.Snappy`](../../Silmaril/Formats/Parquet/WholeFile/Ordered/Codec/Snappy/Thms.lean)
lifts these to whole files. `int32_snappy` and `byteArray_snappy` show that
every Snappy chunk of an `Ordered.Codec` derivation satisfies
`SnappyChunkWire`: each page additionally satisfies `PageBody.Holds` under
codec 1.

## Common PLAIN callback and LZ4_RAW chunks

[`FlatColumn.Plain.decodePage`](../../Silmaril/Formats/Parquet/FlatColumn/Plain/Defs.lean)
is the common PLAIN page callback for any `ScalarPage.Kind`. It generalizes
`Plain.ByteArray.File.decodePage`: page parameters, including the footer codec,
come from the header and chunk metadata, and `ScalarPage.decode` does the rest.
`plain_decodePage_holds` proves it supplies `Holds` and `Fits` for a specified
codec.

`FlatColumn.CodecProfile.lz4Raw` admits codec-7 chunks in the common column
walk. Their pages carry no CRC, as for the other non-Snappy profiles.
