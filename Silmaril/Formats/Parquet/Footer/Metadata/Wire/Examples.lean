module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Thms
public import Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import Silmaril.Formats.ThriftCompact.Wire.Thms

/-! Typed projection of the original FileMetaData and its nested structs. -/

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

private def rootSpans : List Traversal.Field :=
  [⟨4, .payload .binary, 5, 12⟩, ⟨5, .payload .i32, 13, 14⟩]

private def leafSpans (s : Nat) : List Traversal.Field :=
  [⟨1, .payload .i32, s + 1, s + 2⟩, ⟨3, .payload .i32, s + 3, s + 4⟩,
   ⟨4, .payload .binary, s + 5, s + 7⟩]

private theorem rootIndex :
    IndexedFieldsWire .canonical footerReader.limits 31 0 4 ((footerBytes.drop 4).take 11) rootSpans := by
  refine .field (.value (v := .binary [115, 99, 104, 101, 109, 97]) (header := [72])
    (payload := [6, 115, 99, 104, 101, 109, 97])
    (FieldHeaderWire.single (delta := 4) rfl (by decide) (by decide) rfl (by decide))
    (.binary (lengthBytes := [6]) (.last 6 (by decide)) (by decide) (by decide))
    (by simp [Value.Fits, footerReader])) ?_
  exact .field (shortInt 4 5 .i32 3 21 6 1 (by decide)) .stop

private theorem rootFields :
    Int32SchemaFields footerReader rootSpans ⟨none, none, none, "schema", some 3⟩ := by
  refine .root rfl rfl rfl (atSpan 5 [6, 115, 99, 104, 101, 109, 97] rfl rfl ?_)
    (atSpan 13 [6] rfl rfl ?_)
  · have utf8 : (Bytes.mk "schema".toUTF8).toList = [115, 99, 104, 101, 109, 97] := by decide +kernel
    simp only [TextWire, utf8]
    exact ⟨.binary (lengthBytes := [6]) (.last 6 (by decide)) (by decide) (by decide), by decide⟩
  · exact .int .i32 (.last 6 (by decide)) (by decide) (by decide)

private def leafBytes (nullable : Bool) (byte : UInt8) : List UInt8 :=
  [21, 2, 37, if nullable then 2 else 0, 24, 1, byte, 0]

private theorem leafIndex (s : Nat) (nullable : Bool) (byte : UInt8) :
    IndexedFieldsWire .canonical footerReader.limits 31 0 s (leafBytes nullable byte) (leafSpans s) := by
  refine .field (shortInt 0 1 .i32 1 21 2 1 (by decide)) ?_
  refine .field (shortInt 1 3 .i32 (if nullable then 1 else 0) 37 (if nullable then 2 else 0) 2
    (by cases nullable <;> decide)) ?_
  exact .field (.value (v := .binary [byte]) (header := [24]) (payload := [1, byte])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by simp [Value.tag]) rfl (by decide))
    (.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp))
    (by simp [Value.Fits, footerReader])) .stop

private theorem leafFields (s : Nat) (nullable : Bool) (byte : UInt8) (name : String)
    (utf8 : (Bytes.mk name.toUTF8).toList = [byte])
    (pos : footerBytes.drop s = leafBytes nullable byte ++ footerBytes.drop (s + 8)) :
    Int32SchemaFields footerReader (leafSpans s)
      ⟨some .int32, none, some (if nullable then .optional else .required), name, none⟩ := by
  have atByte (i : Nat) : footerBytes.drop (s + i) =
      (leafBytes nullable byte ++ footerBytes.drop (s + 8)).drop i := by rw [← List.drop_drop, pos]
  refine .leaf nullable (atSpan (s + 1) [2] rfl ?_ ?_) rfl
    (atSpan (s + 3) [if nullable then 2 else 0] rfl ?_ ?_) (atSpan (s + 5) [1, byte] rfl ?_ ?_) rfl
  · simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd, atByte 1, atByte 2]; rfl
  · exact .int .i32 (.last 2 (by decide)) (by decide) (by decide)
  · simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd, atByte 3, atByte 4]; rfl
  · cases nullable <;> exact .int .i32 (VarintWire.single (by decide) (by decide)) (by decide) (by decide)
  · simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd, atByte 5, atByte 7]; rfl
  · simp only [TextWire, utf8]
    exact ⟨.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp), by simp [footerReader]⟩

private theorem yLeafFields : Int32SchemaFields footerReader (leafSpans 15) (leaf "y") :=
  leafFields 15 true 121 "y" (by decide +kernel) rfl

private theorem xLeafFields : Int32SchemaFields footerReader (leafSpans 23) RequiredChunk.MixedGzipExamples.leaf :=
  leafFields 23 false 120 "x" (by decide +kernel) rfl

private theorem zLeafFields : Int32SchemaFields footerReader (leafSpans 31) (leaf "z") :=
  leafFields 31 true 122 "z" (by decide +kernel) rfl

/-- Each callback stops just after its own STOP. -/
theorem typedSchemaElements :
    readSchemaElement footerReader 4 = .ok (⟨none, none, none, "schema", some 3⟩, 15) ∧
    readSchemaElement footerReader 15 = .ok (leaf "y", 23) ∧
    readSchemaElement footerReader 23 = .ok (RequiredChunk.MixedGzipExamples.leaf, 31) ∧
    readSchemaElement footerReader 31 = .ok (leaf "z", 39) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact readSchemaElement_wire (reader := footerReader) (suffix := footerBytes.drop 15)
      rfl rootIndex (by decide) (by rw [slice]; rfl) rootFields
  · exact readSchemaElement_wire (reader := footerReader) (suffix := footerBytes.drop 23)
      rfl (leafIndex 15 true 121) (by decide) (by rw [slice]; rfl) yLeafFields
  · exact readSchemaElement_wire (reader := footerReader) (suffix := footerBytes.drop 31)
      rfl (leafIndex 23 false 120) (by decide) (by rw [slice]; rfl) xLeafFields
  · exact readSchemaElement_wire (reader := footerReader) (suffix := footerBytes.drop 39)
      rfl (leafIndex 31 true 122) (by decide) (by rw [slice]; rfl) zLeafFields

/-- Field 2 holds the root followed by y, x and z. Each element has
an independent structural index and typed fields at the same offsets. -/
theorem schemaWire : StructListWire footerReader (Int32SchemaFields footerReader) 3 39 metadata.schema := by
  refine ⟨[76], (footerBytes.drop 4).take 35, footerBytes.drop 39,
    [rootSpans, leafSpans 15, leafSpans 23, leafSpans 31], .short rfl rfl (by decide), by decide,
    ?_, ?_, by rw [slice]; rfl, rfl⟩
  · exact .cons rootIndex (by decide)
      (.cons (leafIndex 15 true 121) (by decide)
        (.cons (leafIndex 23 false 120) (by decide) (.cons (leafIndex 31 true 122) (by decide) .nil)))
  · exact .cons rootFields (.cons yLeafFields (.cons xLeafFields (.cons zLeafFields .nil)))

theorem typedSchema : readSchema footerReader 3 = .ok (metadata.schema, 39) :=
  readSchema_wire schemaWire

/-- The original file declares version 2 and two rows, with no creator
or encryption fields. Both typed lists occupy their full indexed spans. -/
theorem fileMetadataFields : Int32FileFields footerReader footerSpans metadata := by
  refine ⟨by simp [footerSpans], atSpan 1 [4] rfl rfl ?_, ⟨3, 39, rfl, schemaWire⟩,
    atSpan 40 [4] rfl rfl ?_, ⟨42, 127, rfl, rowGroupsWire⟩, rfl⟩
  all_goals exact .int _ (.last 4 (by decide)) (by decide) (by decide)

/-- The entire extracted footer is one indexed struct through its STOP. -/
theorem fileMetadataWire : Int32MetadataWire footerReader 0 128 metadata :=
  ⟨31, footerBytes, [], footerSpans, rfl, footerFieldsWire 25, by decide, by simp [slice],
    by decide +kernel, fileMetadataFields⟩

/-- The file callback consumes the final STOP at 127. -/
theorem typedFileMetadata : Footer.readMetadataPrefix footerReader 0 = .ok (metadata, 128) :=
  readMetadataPrefix_wire fileMetadataWire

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
