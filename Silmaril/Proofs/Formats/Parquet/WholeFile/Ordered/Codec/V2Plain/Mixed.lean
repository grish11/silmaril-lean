module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.ExampleBytes
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Binary.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Examples
import all Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Examples
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Examples
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Mixed

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Formats.Parquet.WholeFile
open Ordered.V2Plain (leaf)
open Ordered.V2Plain.Examples (types name char typeByte field root schema columns ordinal
  rootSpans leafSpans groupSpans fileSpans schemaIndex)
open Ordered.Codec.V2Plain
open Ordered.Codec.V2Plain.Examples (source limits)
open Silmaril.Relational ThriftCompact ThriftCompact.Wire Footer.Wire
open FlatColumn.Expanded.OrderedInt32.Examples
  (shortInt encodings singlePath encodingWire metadataSpans chunkSpans chunkWire optionalFrame optionalFrames)
open FlatColumn.Expanded.OptionalChunkBytesExamples (headerBytes)

private def chunk (b : Bool) : Footer.ColumnChunk :=
  let c := Ordered.V2Plain.Examples.chunk b
  { c with metadata := { c.metadata with codec := if b then 1 else 0, totalCompressedSize := if b then 29 else 27 } }

private def group : Footer.RowGroup := ⟨[chunk false, chunk true], 54, 2, none, none⟩

private def metadata : Footer.Metadata := { Ordered.V2Plain.Examples.metadata with rowGroups := [group] }

private def footer := (Ordered.V2Plain.Examples.footer.set 71 2).set 77 58
private def reader : Traversal.Reader := ⟨Footer.fileBytes source 60 148, {}, .canonical⟩
private theorem slice : reader.source.toList = footer := by decide +kernel

private def columnBytes (b : Bool) : List UInt8 :=
  [21, typeByte b, 25, 37, 0, 6, 25, 24, 1, char b, 21, if b then 2 else 0, 22, 4, 22, 54,
    22, if b then 58 else 54, 38, if b then 62 else 8, 0]

private theorem columnIndex (d s : Nat) (b : Bool) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 s (columnBytes b) (metadataSpans s 1) :=
  .field (shortInt 0 1 .i32 (if b then 6 else 1) 21 (typeByte b) 1 (by cases b <;> decide)) <|
  .field (encodings d) <| .field (singlePath d (char b)) <|
  .field (shortInt 3 4 .i32 (if b then 1 else 0) 21 (if b then 2 else 0) 1 (by cases b <;> decide)) <|
  .field (shortInt 4 5 .i64 2 22 4 1 (by decide)) <|
  .field (shortInt 5 6 .i64 27 22 54 1 (by decide)) <|
  .field (shortInt 6 7 .i64 (if b then 29 else 27) 22 (if b then 58 else 54) 1 (by cases b <;> decide)) <|
  .field (shortInt 7 9 .i64 (if b then 31 else 4) 38 (if b then 62 else 8) 2 (by cases b <;> decide)) .stop

private theorem chunksIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 3) 32 ((footer.drop 32).take 50)
      [chunkSpans 32 56, chunkSpans 57 81] :=
  .cons (chunkWire 32 (columnIndex d 35 false) (by decide)) (by decide)
    (.cons (chunkWire 57 (columnIndex d 60 true) (by decide)) (by decide) .nil)

private theorem groupIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 4) 0 30 ((footer.drop 30).take 57) groupSpans := by
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (chunksIndex d) (by decide)) ?_
  exact .field (shortInt 1 2 .i64 54 22 108 1 (by decide)) (.field (shortInt 2 3 .i64 2 22 4 1 (by decide)) .stop)

private theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [60])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 2 22 4 1 (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (.cons (groupIndex 25) (by decide) .nil) (by decide)) .stop

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : footer.drop s = bytes ++ footer.drop (s + bytes.length))
    (body : wire bytes value) : FieldAt reader spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {c : UInt8} (eq : (Bytes.mk s.toUTF8).toList = [c]) :
    TextWire reader [1, c] s := by
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp), by simp [reader]⟩

private theorem rootFields : FlatSchemaFields types reader rootSpans root :=
  .root rfl rfl rfl (atSpan 5 [1, 115] rfl rfl (text (by decide +kernel)))
    (atSpan 8 [4] rfl rfl (.int _ (.last 4 (by decide)) (by decide) (by decide)))

private theorem leafFields (b : Bool) :
    FlatSchemaFields types reader (leafSpans (if b then 18 else 10)) (leaf (field b)) := by
  let s := if b then 18 else 10
  have typed : leaf (field b) = ⟨some (types [name b]).physical, none, some .optional, name b, none⟩ := by
    cases b <;> rfl
  rw [typed]
  refine .leaf true (atSpan (s + 1) [typeByte b] rfl ?_ ?_) rfl
    (atSpan (s + 3) [2] rfl ?_ (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan (s + 5) [1, char b] rfl ?_ (text (by cases b <;> decide +kernel))) rfl
  all_goals cases b <;> first
    | rfl
    | exact .int _ (VarintWire.single (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem columnFields (b : Bool) :
    FlatColumnFields types reader (metadataSpans (if b then 60 else 35) 1) (chunk b).metadata := by
  let s := if b then 60 else 35
  have codes : ListWire reader .i32 (IntWire reader .i32) [37, 0, 6] [0, 3] :=
    ⟨[37], [0, 6], rfl, .short rfl rfl (by decide), encodingWire, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, char b] [name b] :=
    ⟨[24], [1, char b], rfl, .short rfl rfl (by simp),
      .cons (text (by cases b <;> decide +kernel)) .nil, by simp [reader]⟩
  refine ⟨by cases b <;> rfl, atSpan (s + 1) [typeByte b] rfl ?_ ?_,
    atSpan (s + 3) [37, 0, 6] rfl ?_ codes, atSpan (s + 7) [24, 1, char b] rfl ?_ path,
    atSpan (s + 11) [if b then 2 else 0] rfl ?_ ?_, atSpan (s + 13) [4] rfl ?_ ?_,
    atSpan (s + 15) [54] rfl ?_ ?_, atSpan (s + 17) [if b then 58 else 54] rfl ?_ ?_,
    atSpan (s + 19) [if b then 62 else 8] rfl ?_ ?_, rfl, rfl, rfl, rfl⟩
  all_goals cases b <;> first
    | rfl
    | exact .int _ (VarintWire.single (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem chunkFields (b : Bool) :
    FlatChunkFields types reader (chunkSpans (if b then 57 else 32) (if b then 81 else 56)) (chunk b) := by
  let s := if b then 57 else 32
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan (s + 1) [0] rfl (by cases b <;> rfl) ?_,
    ?_, rfl, rfl, rfl, rfl⟩
  · change IntWire reader .i64 [0] 0
    exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · refine ⟨s + 3, columnBytes b, footer.drop (s + 24), 31, metadataSpans (s + 3) 1, ?_, ?_,
      rfl, columnIndex 30 _ b, ?_, ?_⟩
    · cases b <;> rfl
    · rw [slice]; cases b <;> rfl
    · cases b <;> decide
    · cases b
      · exact columnFields false
      · exact columnFields true

private theorem groupFields : FlatGroupFields types reader groupSpans group := by
  refine ⟨?_, atSpan 83 [108] rfl rfl ?_, atSpan 85 [4] rfl rfl ?_, rfl, rfl⟩
  · exact ⟨31, 82, rfl, [44], _, footer.drop 82, _, .short rfl rfl (by decide), by decide,
      chunksIndex 29, .cons (chunkFields false) (.cons (chunkFields true) .nil), by rw [slice]; rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem fileWire : FlatMetadataWire types reader 0 88 metadata := by
  refine ⟨31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 27 [4] rfl rfl ?_, ?_, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 26, rfl, [60], _, footer.drop 26, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons (leafFields false) (.cons (leafFields true) .nil)), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨29, 87, rfl, [28], _, [0], _, .short rfl rfl (by decide), by decide,
      .cons (groupIndex 27) (by decide) .nil, .cons groupFields .nil, by rw [slice]; rfl, rfl⟩

private theorem validFooter : Footer.FlatTypedValid types 60 2 metadata where
  version := .inr rfl
  depthFits := by decide
  schema := Ordered.V2Plain.Examples.validFooter.schema
  rows := rfl
  groups := by
    intro g mem
    cases List.mem_singleton.mp mem
    refine ⟨by decide, by decide, rfl, ?_⟩
    simp [group, chunk, Ordered.V2Plain.Examples.chunk, Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

private def bFrame : Page.Frame := ⟨⟨6, 8, none, .dataV2 ⟨2, 1, 2, 0, 2, 0, true⟩⟩, ⟨31, 52⟩, ⟨52, 60⟩⟩

private theorem bFrames : Page.HeaderWire.ChunkFrames limits.column.framing source ⟨31, 60⟩ [bFrame] := by
  let hdr := headerBytes.set 5 16
  have h : Page.HeaderWire.sourceSlice source 31 52 = hdr := by decide +kernel
  refine ⟨by decide, by decide +kernel, by decide, ?_⟩
  refine .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩ (.nil 60)
  change Page.HeaderWire.HeaderV2Wire {} (Page.HeaderWire.sourceSlice source 31 52) bFrame.value
  rw [h]
  let fields := FlatColumn.Expanded.OptionalChunkBytesExamples.headerFields.set 2 (3, .int .i32 8)
  refine ⟨fields, ?_, ?_, ?_⟩
  · exact FieldsWire.i32 21 6 1 (by decide) <|
      FieldsWire.i32 21 12 1 (by decide) <|
      FieldsWire.i32 21 16 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 92 5 (by decide)
        (FieldsWire.i32 21 4 1 (by decide) <|
          FieldsWire.i32 21 2 1 (by decide) <|
          FieldsWire.i32 21 4 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <|
          FieldsWire.i32 21 4 1 (by decide) <|
          FieldsWire.i32 21 0 1 (by decide) <| .stop 6) (.stop 8)
  · simp [Wire.Fits, Wire.Value.Fits, FieldsFit, fields, FlatColumn.Expanded.OptionalChunkBytesExamples.headerFields]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, ?_⟩⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, by decide⟩

/-- Preamble 4, one literal zero, then a three-byte COPY_2 at
distance one. The copy reads back bytes it has just produced. -/
private theorem block : Compression.Snappy.Wire.Decodes [4, 0, 0, 10, 1, 0] [0, 0, 0, 0] := by
  refine ⟨⟨4, [.literal [0], .copy 1 3]⟩, ⟨[4], _, rfl, ⟨.last 4 (by decide), by decide⟩, ?_, rfl⟩, ?_⟩
  · exact .cons (.literalShort (tag := 0) (bytes := [0]) (by decide) (by decide) rfl)
      (.cons (.copy2 (tag := 10) (offset := [1, 0]) (by decide) rfl) .nil)
  · exact .cons (.literal [0]) (.cons (.copy 3 (by decide) (by decide)) (.nil _))

private theorem ySlots : Slots .uncompressed source (optionalFrame 4) (.int32 .optional) [some (5 : Int32), none] := by
  refine ⟨_, .optional, .ofList [3, 1], [5, 0, 0, 0], rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · let run := Hybrid.Run.packed 1 [1]
    have mask := Hybrid.Wire.next (width := 1) (remaining := 2) (run := run)
      (by decide) (by unfold Hybrid.Run.Valid; decide) (by decide) .empty
    rw [show run.wire 1 ++ [] = [3, 1] by decide +kernel,
      show (run.values 1).take 2 ++ [] = [1, 0] by decide +kernel] at mask
    exact ⟨[1, 0], mask, rfl⟩
  · exact ⟨1, 2, 0, 2, some true, rfl, by decide, by decide, rfl, [5, 0, 0, 0], by decide +kernel,
      rfl, rfl, .uncompressed, rfl, rfl⟩
  · exact ⟨[[5, 0, 0, 0]], rfl, .cons ⟨rfl, rfl⟩ .nil⟩

private theorem bSlots : Slots .snappy source bFrame (.byteArray .optional) [none, some Bytes.empty] := by
  refine ⟨_, .optional, .ofList [3, 2], [0, 0, 0, 0], rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact ⟨[0, 1], Int32ByteArrayGroup.V2Plain.ByteArray.Examples.levels, rfl⟩
  · exact ⟨1, 2, 0, 2, some true, rfl, by decide, by decide, rfl, [4, 0, 0, 10, 1, 0], by decide +kernel,
      rfl, rfl, .snappy, rfl, block⟩
  · refine ⟨rfl, ?_⟩
    change ∀ x ∈ [Bytes.empty], x.length < Plain.ByteArray.lengthLimit
    simp [Plain.ByteArray.lengthLimit]

private theorem fits (b : Bool) : Int32ByteArrayGroup.V2Plain.ChunkFits limits.column group (chunk b) :=
  ⟨by decide, by simp [chunk, Ordered.V2Plain.Examples.chunk], by simp [chunk, Ordered.V2Plain.Examples.chunk],
    rfl, rfl, by decide +revert, by decide +revert⟩

private def mixed : File limits where
  bytes := source
  fileCap := by decide +kernel
  footer := ⟨60, 148⟩
  metadata := metadata
  types := types
  framed := by constructor <;> decide +kernel
  wire := by
    rw [show Footer.footerLength source = 88 by decide +kernel]
    exact fileWire
  validated := validFooter
  schema := schema
  leaves := Ordered.V2Plain.Examples.mixed.leaves
  groups := [columns]
  ordered := by
    refine .cons ⟨rfl, ?_⟩ .nil
    intro i
    rcases ordinal i with rfl | rfl
    · refine ⟨chunk false, rfl, rfl, fits false, .uncompressed, ⟨4, 31⟩, [optionalFrame 4],
        [[some (5 : Int32), none]], rfl, by decide +kernel, optionalFrames 4 (by decide +kernel) (by decide +kernel),
        .cons ⟨ySlots, ?_, ?_, trivial⟩ .nil, rfl⟩
      · intro _ eq; contradiction
      · unfold Int32ByteArrayGroup.V2Plain.PageFits; decide
    · refine ⟨chunk true, rfl, rfl, fits true, .snappy, ⟨31, 60⟩, [bFrame], [[none, some Bytes.empty]],
        rfl, by decide +kernel, bFrames, .cons ⟨bSlots, ?_, ?_, ?_⟩ .nil, rfl⟩
      · intro _ eq; contradiction
      · unfold Int32ByteArrayGroup.V2Plain.PageFits; decide
      · change ∀ x ∈ [Bytes.empty], x.length ≤ 0
        simp

public theorem mixed_read : source.length = 156 ∧
    ∃ rows : Scan.Table schema WholeFile.Value, Ordered.Codec.readFile limits source = .ok ⟨schema, rows⟩ ∧
      Ordered.readFile Ordered.V2Plain.Examples.limits Ordered.V2Plain.Examples.source = .ok ⟨schema, rows⟩ ∧
      rows.map (Ordered.V2Plain.Binary.row ⟨2, Fin.rev⟩) =
        [[none, some (.int32 5)], [some (.binary []), none]] := by
  have read := mixed.readFile_complete
  have original := Ordered.V2Plain.Examples.mixed.readFile_complete Ordered.V2Plain.Examples.readerFits
  exact ⟨by decide +kernel, mixed.denote.rows, read, original, rfl⟩

open Ordered.V2Plain.Binary (row)
open Arrow.RecursiveSchema.Binary.Stream.Writer (emit Readback)

public theorem mixed_ipc :
    let output : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { slots := 4
        schema := { depth := 1, ipc := { batches := 1, fields := 2, rows := 2, metadataBytes := 240, bodyBytes := 40 } } }
    let q : Scan.Projection schema := ⟨2, Fin.rev⟩
    ∃ (rows : Scan.Table schema WholeFile.Value) (bytes : KBytes),
      Ordered.Codec.readFile limits source = .ok ⟨schema, rows⟩ ∧
      emit output (Ordered.V2Plain.Binary.schema q) [⟨rows.length, rows.map (row q)⟩] = .ok bytes ∧
      bytes.len = 520 ∧ Readback output (Ordered.V2Plain.Binary.schema q)
        [⟨2, [[none, some (.int32 5)], [some (.binary []), none]]⟩] bytes := by
  intro output q
  have caps : Ordered.V2Plain.Binary.Writer.Bounds output q mixed.groups := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro g mem
    cases List.mem_singleton.mp mem
    constructor <;> decide +kernel
  have written := mixed.emit_ipc q caps
  obtain ⟨_, _, _, _, _, _, _, recovered⟩ := mixed.readGroups_emit q caps
  refine ⟨mixed.denote.rows, _, mixed.readFile_complete, written, ?_, recovered⟩
  -- Only the length is borrowed from the codec-0 regression.
  obtain ⟨bytes, converted, size, _⟩ := Ordered.V2Plain.Examples.mixed_ipc
  rw [Ordered.V2Plain.Examples.mixed_reordered_convert] at converted
  change (emit output (Ordered.V2Plain.Binary.schema q) (mixed.groups.map (Ordered.V2Plain.Binary.batch q))).mapError
    RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Error.writer = .ok bytes at converted
  erw [written] at converted
  exact (congrArg KBytes.len (Except.ok.inj converted)).trans size

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Mixed
