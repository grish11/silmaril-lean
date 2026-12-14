module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Thms
public import Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import Silmaril.Formats.ThriftCompact.Wire.Thms

/-! Typed projection of the original footer's row group, column chunks and metadata. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

open ThriftCompact ThriftCompact.Wire Footer.Wire

private theorem singleComponent (text : String) (byte : UInt8)
    (utf8 : (Bytes.mk text.toUTF8).toList = [byte]) :
    ListWire footerReader .binary (TextWire footerReader) [24, 1, byte] [text] := by
  refine ⟨[24], [1, byte], rfl, .short rfl rfl (by simp), .cons (bytes := [1, byte]) ?_ .nil,
    by simp [footerReader]⟩
  simp only [TextWire, utf8]
  exact ⟨.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp), by simp [footerReader]⟩

private theorem pathWire : ListWire footerReader .binary (TextWire footerReader) [24, 1, 121] ["y"] :=
  singleComponent "y" 121 (by decide +kernel)

/-- Field 3 is a one-component UTF-8 path, ending at the codec field. -/
theorem yTypedPath : readPath footerReader 55 = .ok (["y"], 58) :=
  readPath_wire (suffix := footerBytes.drop 58) pathWire (by rw [slice]; rfl)

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType} {wire : List UInt8 → α → Prop}
    {value : α} (start : Nat) (bytes : List UInt8)
    (span : spans.filter (·.id == id) = [⟨id, .payload type, start, start + bytes.length⟩])
    (pos : footerBytes.drop start = bytes ++ footerBytes.drop (start + bytes.length))
    (body : wire bytes value) : FieldAt footerReader spans id type wire value :=
  ⟨start, bytes, _, span, by rw [slice]; exact pos, body⟩

private theorem encodingList : ListWire footerReader .i32 (IntWire footerReader .i32) [37, 0, 6] [0, 3] :=
  ⟨[37], [0, 6], rfl, .short rfl rfl (by decide), encodingWire, by decide⟩

/-- Physical type code 1, encoding IDs 0 and 3, codec 0, two slots,
both sizes 27 and page offset 52. The four optional fields are absent. -/
theorem yColumnFields : Int32ColumnFields footerReader yMetadataSpans (column "y" 52).metadata := by
  refine ⟨rfl, atSpan 49 [2] rfl rfl ?_,
    atSpan 51 [37, 0, 6] rfl rfl encodingList,
    atSpan 55 [24, 1, 121] rfl rfl pathWire, atSpan 59 [0] rfl rfl ?_, atSpan 61 [4] rfl rfl ?_,
    atSpan 63 [54] rfl rfl ?_, atSpan 65 [54] rfl rfl ?_, atSpan 67 [104] rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

/-- The reader returns the fixture's entire typed record and leaves the
enclosing ColumnChunk STOP at 69 unread. -/
theorem yTypedMetadata : readColumnMetadata footerReader 48 = .ok ((column "y" 52).metadata, 69) :=
  readColumnMetadata_wire (reader := footerReader) (suffix := footerBytes.drop 69)
    rfl (yMetadataWire 30) (by decide) (by rw [slice]; rfl) yColumnFields

private theorem xColumnFields :
    Int32ColumnFields footerReader (metadataSpans 73 1) RequiredChunk.TwoColumnExamples.xColumn.metadata := by
  refine ⟨rfl, atSpan 74 [2] rfl rfl ?_,
    atSpan 76 [37, 0, 6] rfl rfl encodingList,
    atSpan 80 [24, 1, 120] rfl rfl (singleComponent "x" 120 (by decide +kernel)),
    atSpan 84 [4] rfl rfl ?_, atSpan 86 [4] rfl rfl ?_, atSpan 88 [60] rfl rfl ?_,
    atSpan 90 [96] rfl rfl ?_, atSpan 92 [8] rfl rfl ?_, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem zColumnFields :
    Int32ColumnFields footerReader (metadataSpans 98 2) (column "z" 79).metadata := by
  have page : IntWire footerReader .i64 [158, 1] 79 :=
    .int .i64 (.more 158 (by decide) (.last 1 (by decide)) (by decide)) (by decide) (by decide)
  refine ⟨rfl, atSpan 99 [2] rfl rfl ?_,
    atSpan 101 [37, 0, 6] rfl rfl encodingList,
    atSpan 105 [24, 1, 122] rfl rfl (singleComponent "z" 122 (by decide +kernel)),
    atSpan 109 [0] rfl rfl ?_, atSpan 111 [4] rfl rfl ?_, atSpan 113 [54] rfl rfl ?_,
    atSpan 115 [54] rfl rfl ?_, atSpan 117 [158, 1] rfl rfl page, rfl, rfl, rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

/-- All three chunks contain just the file offset and the nested metadata. -/
private theorem localChunk (start : Nat) {bytes : List UInt8} {spans : List Traversal.Field}
    {m : Footer.ColumnMetadata}
    (wire : IndexedFieldsWire .canonical footerReader.limits 31 0 (start + 3) bytes spans)
    (count : spans.length ≤ footerReader.limits.maxStructFields)
    (typed : Int32ColumnFields footerReader spans m)
    (zero : footerBytes.drop (start + 1) = 0 :: footerBytes.drop (start + 2))
    (pos : footerBytes.drop (start + 3) = bytes ++ footerBytes.drop (start + 3 + bytes.length)) :
    Int32ChunkFields footerReader (chunkSpans start (start + 3 + bytes.length))
      ⟨0, m, none, none, none, none⟩ := by
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan (start + 1) [0] rfl zero ?_, ?_, rfl, rfl, rfl, rfl⟩
  · change IntWire footerReader .i64 [0] 0
    exact .int .i64 (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨_, bytes, _, 31, spans, rfl, by rw [slice]; exact pos, rfl, wire, count, typed⟩

theorem yChunkFields : Int32ChunkFields footerReader (chunkSpans 45 69) (column "y" 52) :=
  localChunk 45 (yMetadataWire 30) (by decide) yColumnFields rfl rfl

/-- The two STOP octets at 68 and 69 belong to different structs. -/
theorem yTypedChunk : readColumnChunk footerReader 45 = .ok (column "y" 52, 70) :=
  readColumnChunk_wire (reader := footerReader) (suffix := footerBytes.drop 70)
    rfl (yChunkWire 29) (by decide) (by rw [slice]; rfl) yChunkFields

theorem columnChunkFields :
    List.Forall₂ (Int32ChunkFields footerReader)
      [chunkSpans 45 69, chunkSpans 70 94, chunkSpans 95 120] group.columns :=
  .cons yChunkFields
    (.cons (localChunk 70 (xMetadataWire 30) (by decide) xColumnFields rfl rfl)
      (.cons (localChunk 95 (zMetadataWire 30) (by decide) zColumnFields rfl rfl) .nil))

/-- RowGroup field 1 recovers y, x and z in footer order and stops at
the next field header. This reads codec IDs without decoding pages. -/
theorem typedChunks : readColumnChunks footerReader 44 = .ok (group.columns, 121) :=
  readColumnChunks_wire (reader := footerReader) (header := [60]) (suffix := footerBytes.drop 121)
    (.short rfl rfl (by decide)) (by decide) (columnChunksWire 29) columnChunkFields (by rw [slice]; rfl)

/-- Three chunks, total byte size 84 and two rows. Both optional fields
are absent from the original row group. -/
theorem rowGroupFields : Int32GroupFields footerReader groupSpans group := by
  refine ⟨?_, atSpan 122 [168, 1] rfl rfl ?_, atSpan 125 [4] rfl rfl ?_, rfl, rfl⟩
  · exact ⟨44, 121, rfl, [60], _, footerBytes.drop 121, _, .short rfl rfl (by decide),
      by decide, columnChunksWire 29, columnChunkFields, by rw [slice]; rfl, rfl⟩
  · exact .int .i64 (.more 168 (by decide) (.last 1 (by decide)) (by decide)) (by decide) (by decide)
  · exact .int .i64 (.last 4 (by decide)) (by decide) (by decide)

/-- The group consumes STOP at 126 and leaves the file's STOP untouched. -/
theorem typedRowGroup : readRowGroup footerReader 43 = .ok (group, 127) :=
  readRowGroup_wire (reader := footerReader) (suffix := [0])
    rfl (rowGroupWire 27) (by decide) (by rw [slice]; rfl) rowGroupFields

theorem rowGroupsWire : StructListWire footerReader (Int32GroupFields footerReader) 42 127 metadata.rowGroups :=
  ⟨[28], _, [0], [groupSpans], .short rfl rfl (by decide), by decide,
    .cons (rowGroupWire 27) (by decide) .nil, .cons rowGroupFields .nil, by rw [slice]; rfl, rfl⟩

/-- The list callback consumes the entire span of FileMetaData field 4. -/
theorem typedRowGroups : readRowGroups footerReader 42 = .ok (metadata.rowGroups, 127) :=
  readRowGroups_wire rowGroupsWire

end Silmaril.Formats.Parquet.FlatColumn.Expanded.OrderedInt32.Examples

namespace Silmaril.Formats.Parquet.Footer.Wire

open ThriftCompact ThriftCompact.Wire Traversal

/-- The path reader counts bytes. An empty component and a two-byte
character both survive at the exact binary and collection caps. -/
theorem pathComponents :
    let r : Reader := ⟨.ofList [0x28, 0, 2, 0xc3, 0xa9, 0xff],
      { maxBinaryBytes := 2, maxCollectionSize := 2 }, .canonical⟩
    readPath r 0 = .ok (["", "é"], 5) := by
  intro r
  have wire : ListWire r .binary (TextWire r) [0x28, 0, 2, 0xc3, 0xa9] ["", "é"] := by
    refine ⟨[0x28], [0, 2, 0xc3, 0xa9], rfl, .short rfl rfl (by decide),
      .cons (bytes := [0]) ?_ (.cons (bytes := [2, 0xc3, 0xa9]) ?_ .nil), by decide⟩
    · have utf8 : (Bytes.mk "".toUTF8).toList = [] := by decide +kernel
      simp only [TextWire, utf8]
      exact ⟨.binary (lengthBytes := [0]) (.last 0 (by decide)) (by decide) (by decide), by decide⟩
    · have utf8 : (Bytes.mk "é".toUTF8).toList = [0xc3, 0xa9] := by decide +kernel
      simp only [TextWire, utf8]
      exact ⟨.binary (lengthBytes := [2]) (.last 2 (by decide)) (by decide) (by decide), by decide⟩
  exact readPath_wire (suffix := [0xff]) wire (by simp [r])

end Silmaril.Formats.Parquet.Footer.Wire
