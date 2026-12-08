module

public import Silmaril.Formats.Parquet.ScalarPage.Defs
public import Silmaril.Formats.Compression.Snappy.Wire.Defs
public import Silmaril.Formats.Compression.Zstd.Format.Defs

/-! # Parquet data-page bodies: stored bytes to exact expanded bytes

`Holds` relates the stored body of one data page to its expanded bytes. It
depends on the column codec id, the exact stored slice, the page version and
both declared sizes, and on nothing else:

- In a V1 page the whole stored body is codec-covered.
- In a V2 page the repetition and definition level prefix is stored raw. The
  value suffix is codec-covered only when the header's `is_compressed` flag
  (default true) is set.

`Expands` gives the codec semantics. It is stated without any decoder or
resource limit, and only for codecs with an independent specification:

- UNCOMPRESSED (0) is the identity.
- SNAPPY (1) is the raw block grammar `Snappy.Wire.Decodes`: the varint
  preamble, literal and copy elements, and `Snappy.Denotes`.
- ZSTD (6) is `Zstd.Format.Decodes`: exactly one standard Zstandard frame,
  with no dictionary, the header grammar, and the content checksum verified
  when present, under some finite budget. Skippable and concatenated frames
  are not specified.
- LZ4_RAW (7) is the `Lz4Raw.Wire` grammar with `Lz4Raw.Denotes` from empty
  history.

Every other codec is unspecified (`False`) here. In particular, `Payload.Decodes`
states GZIP through `Gzip.decoder` equality, a decoder result rather than an
independent specification.

Resource limits are the separate `Fits`. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- Exact expansion of one codec-covered slice, for the specified codecs. -/
def Expands : Payload.Codec → List UInt8 → List UInt8 → Prop
  | .uncompressed, stored, expanded => expanded = stored
  | .snappy, stored, expanded => Snappy.Wire.Decodes stored expanded
  | .zstd, stored, expanded => Zstd.Format.Decodes stored expanded
  | .lz4Raw, stored, expanded => ∃ block, Lz4Raw.Wire stored block ∧ Lz4Raw.Denotes none [] block expanded
  | _, _, _ => False

/-- The codecs `Expands` specifies. -/
def Specified : Payload.Codec → Prop
  | .uncompressed | .snappy | .zstd | .lz4Raw => True
  | _ => False

/-- The specified codecs whose payload decoder is also proved complete for `Expands`. -/
def Complete : Payload.Codec → Prop
  | .uncompressed | .lz4Raw => True
  | _ => False

/-- The expanded bytes of a page body: the whole V1 body, or the raw V2 level
prefix and the expanded V2 value suffix. -/
inductive Expanded where
  | v1 (body : List UInt8)
  | v2 (levels values : List UInt8)
  deriving DecidableEq, Repr

/-- The codec-covered slice under `codecId`, of exact stored and expanded sizes. -/
def CodecSlice (codecId : Int) (compressed uncompressed : Nat) (stored expanded : List UInt8) : Prop :=
  stored.length = compressed ∧ expanded.length = uncompressed ∧
    ∃ codec, Payload.Codec.ofId codecId = some codec ∧ Expands codec stored expanded

/-- One data page body. `codecId` is the column's footer codec. -/
def Holds (codecId : Int) (sizes : ScalarPage.Sizes) (version : ScalarPage.Version)
    (stored : List UInt8) : Expanded → Prop
  | .v1 body =>
    (∃ definitionEncoding repetitionEncoding, version = .v1 definitionEncoding repetitionEncoding) ∧
      CodecSlice codecId sizes.compressed sizes.uncompressed stored body
  | .v2 levels values =>
    ∃ nulls rows repetitionBytes definitionBytes isCompressed,
      version = .v2 nulls rows repetitionBytes definitionBytes isCompressed ∧
      repetitionBytes + definitionBytes ≤ sizes.compressed ∧
      repetitionBytes + definitionBytes ≤ sizes.uncompressed ∧
      levels.length = repetitionBytes + definitionBytes ∧
      ∃ encoded, stored = levels ++ encoded ∧
        CodecSlice (ScalarPage.v2Codec codecId isCompressed)
          (sizes.compressed - (repetitionBytes + definitionBytes))
          (sizes.uncompressed - (repetitionBytes + definitionBytes)) encoded values

/-- Resource limits, separate from the semantics. -/
def Fits (limits : ScalarPage.Limits) (sizes : ScalarPage.Sizes) : Prop :=
  sizes.compressed ≤ limits.compressedBytes ∧ sizes.uncompressed ≤ limits.uncompressedBytes

end Silmaril.Formats.Parquet.PageBody
