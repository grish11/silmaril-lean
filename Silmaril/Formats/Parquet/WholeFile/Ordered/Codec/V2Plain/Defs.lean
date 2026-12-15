module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Reader.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Column.Defs
public import Silmaril.Formats.Parquet.PageBody.Defs
public import Silmaril.Formats.Compression.Checksum.CRC32Spec

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain

open Silmaril.Relational
open Int32ByteArrayGroup (Limits)

/-- PLAIN values in the expanded suffix. Null slots consume no bytes.
Every present Binary value contributes its length word, even when empty. -/
def Values : (k : Kind) → List UInt8 → List (Option (Value k)) → Prop
  | .int32 _, raw, xs => FlatColumn.Expanded.PlainInt32 raw (xs.filterMap id)
  | .byteArray _, raw, xs => raw = Int32ByteArrayGroup.V2Plain.ByteArray.slotWire xs ∧
      ∀ x ∈ xs.filterMap id, x.length < Plain.ByteArray.lengthLimit

/-- Levels are outside the codec-covered suffix. The byte-bound header
resolves an absent compression flag to true. False selects codec 0. -/
def Slots (codec : ChunkCodec) (source : Bytes) (f : Page.Frame) (k : Kind)
    (xs : List (Option (Value k))) : Prop :=
  ∃ (i : Page.DataV2) (flat : FlatPage.Layout) (ds : Bytes) (raw : List UInt8),
    f.value.kind = .dataV2 i ∧ i.encoding = 0 ∧ i.repetitionBytes = 0 ∧ i.numRows = i.numValues ∧
    xs.countP Option.isNone = i.numNulls ∧ k.layout.levels.layout? = some flat ∧
    FlatPage.MaskWire flat i.numValues ds (xs.map Option.isSome) ∧
    PageBody.Holds codec.profile.id ⟨f.value.compressedSize, f.value.uncompressedSize⟩
      (.v2 i.numNulls i.numRows i.repetitionBytes i.definitionBytes (some i.isCompressed))
      (FlatColumn.frameBody source f).toList (.v2 ds.toList raw) ∧ Values k raw xs

/-- Snappy checks a declared CRC over the entire stored body even
when the V2 flag is false. Codec 0 rejects a declared CRC. -/
def Checksum (codec : ChunkCodec) (source : Bytes) (f : Page.Frame) : Prop :=
  ∀ crc, f.value.crc = some crc →
    codec = .snappy ∧ Compression.crc32Spec (FlatColumn.frameBody source f).toList = crc

def ValueCap (limit : Nat) : (k : Kind) → List (Option (Value k)) → Prop
  | .int32 _, _ => True
  | .byteArray _, xs => ∀ x ∈ xs.filterMap id, x.length ≤ limit

/-- Each chunk selects its own footer codec. The addressed frames
consume the entire stored span. Limits apply to both sizes. -/
def Column (limits : Limits) (source : Bytes) (footerStart : Nat)
    (g : Footer.RowGroup) (c : Footer.ColumnChunk) (k : Kind) (xs : List (Option (Value k))) : Prop :=
  c.metadata.numValues = g.numRows ∧ Int32ByteArrayGroup.V2Plain.ChunkFits limits.column g c ∧
  ∃ codec : ChunkCodec, ∃ span frames pages,
    c.metadata.codec = codec.profile.id ∧ Page.columnSpan footerStart c.metadata = some span ∧
    Page.HeaderWire.ChunkFrames limits.column.framing source span frames ∧
    List.Forall₂ (fun f vs => Slots codec source f k vs ∧ Checksum codec source f ∧
      Int32ByteArrayGroup.V2Plain.PageFits limits.column f.value ∧ ValueCap limits.maxValueBytes k vs) frames pages ∧
    xs = pages.flatten

/-- Independent mixed-codec files meeting the ordered reader's limits.
All groups cover every leaf. No open, read or expansion result is assumed. -/
structure File (limits : Limits) where
  bytes : Bytes
  fileCap : bytes.length ≤ limits.maxFileBytes
  footer : Footer.Span
  metadata : Footer.Metadata
  types : List String → Footer.FlatType
  framed : Footer.Framed limits.snapshot.footer.maxFooterBytes bytes footer
  wire : Footer.Wire.FlatMetadataWire types
    ⟨Footer.fileBytes bytes footer.start footer.stop, limits.snapshot.footer.compact, limits.snapshot.footer.varintMode⟩
    0 (Footer.footerLength bytes) metadata
  validated : Footer.FlatTypedValid types footer.start limits.snapshot.maxSchemaDepth metadata
  schema : Scan.Schema String Kind
  leaves : metadata.schema.tail = List.ofFn (fun i => Ordered.V2Plain.leaf (schema.kind i))
  groups : List (Scan.Columns schema Value)
  ordered : List.Forall₂ (fun g cols => cols.rowCount = g.numRows.toNat ∧
    ∀ i : Fin schema.width, ∃ c, g.columns[i.val]? = some c ∧
      Column limits bytes footer.start g c (schema.kind i).2 (cols.values i)) metadata.rowGroups groups

def File.denote {limits : Limits} (file : File limits) : Scan.Observation String Value :=
  ⟨file.schema, (file.groups.map AlignedColumns.toRows).flatten⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain
