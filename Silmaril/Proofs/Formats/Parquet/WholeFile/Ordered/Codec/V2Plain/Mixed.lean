module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.ExampleBytes
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Layout.Thms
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

/-- Vary only field 6 of the b chunk. Both declarations have a
one-byte Compact zigzag value, at absolute offset 135. -/
private def input (short : Bool) := if short then Bytes.ofList (source.toList.set 135 52) else source

private def total (short b : Bool) : Int := if b && short then 26 else 27
private def word (short b : Bool) : UInt8 := if b && short then 52 else 54

variable (short : Bool)

private def chunk (b : Bool) : Footer.ColumnChunk :=
  let c := Ordered.V2Plain.Examples.chunk b
  { c with metadata := { c.metadata with
      codec := if b then 1 else 0
      totalCompressedSize := if b then 29 else 27
      totalUncompressedSize := total short b } }

private def group : Footer.RowGroup := ⟨[chunk short false, chunk short true], 54, 2, none, none⟩

private def metadata : Footer.Metadata := { Ordered.V2Plain.Examples.metadata with rowGroups := [group short] }

private def footer := ((Ordered.V2Plain.Examples.footer.set 71 2).set 77 58).set 75 (word short true)
private def reader : Traversal.Reader := ⟨Footer.fileBytes (input short) 60 148, {}, .canonical⟩
private theorem slice : (reader short).source.toList = footer short := by decide +kernel +revert

private def columnBytes (b : Bool) : List UInt8 :=
  [21, typeByte b, 25, 37, 0, 6, 25, 24, 1, char b, 21, if b then 2 else 0, 22, 4, 22, word short b,
    22, if b then 58 else 54, 38, if b then 62 else 8, 0]

private theorem columnIndex (d s : Nat) (b : Bool) :
    IndexedFieldsWire .canonical (reader short).limits (d + 1) 0 s (columnBytes short b) (metadataSpans s 1) :=
  .field (shortInt 0 1 .i32 (if b then 6 else 1) 21 (typeByte b) 1 (by cases b <;> decide)) <|
  .field (encodings d) <| .field (singlePath d (char b)) <|
  .field (shortInt 3 4 .i32 (if b then 1 else 0) 21 (if b then 2 else 0) 1 (by cases b <;> decide)) <|
  .field (shortInt 4 5 .i64 2 22 4 1 (by decide)) <|
  .field (shortInt 5 6 .i64 (total short b) 22 (word short b) 1 (by decide +revert)) <|
  .field (shortInt 6 7 .i64 (if b then 29 else 27) 22 (if b then 58 else 54) 1 (by cases b <;> decide)) <|
  .field (shortInt 7 9 .i64 (if b then 31 else 4) 38 (if b then 62 else 8) 2 (by cases b <;> decide)) .stop

private theorem chunksIndex (d : Nat) :
    IndexedStructsWire .canonical (reader short).limits (d + 3) 32 (((footer short).drop 32).take 50)
      [chunkSpans 32 56, chunkSpans 57 81] :=
  .cons (chunkWire 32 (columnIndex short d 35 false) (by decide)) (by decide +revert)
    (.cons (chunkWire 57 (columnIndex short d 60 true) (by decide)) (by decide +revert) .nil)

private theorem groupIndex (d : Nat) :
    IndexedFieldsWire .canonical (reader short).limits (d + 4) 0 30 (((footer short).drop 30).take 57) groupSpans := by
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (chunksIndex short d) (by decide +revert)) ?_
  exact .field (shortInt 1 2 .i64 54 22 108 1 (by decide)) (.field (shortInt 2 3 .i64 2 22 4 1 (by decide)) .stop)

private theorem fileIndex : IndexedFieldsWire .canonical (reader short).limits 31 0 0 (footer short) fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [60])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 2 22 4 1 (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (.cons (groupIndex short 25) (by decide +revert) .nil) (by decide +revert)) .stop

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : (footer short).drop s = bytes ++ (footer short).drop (s + bytes.length))
    (body : wire bytes value) : FieldAt (reader short) spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice short]; exact data, body⟩

private theorem text {s : String} {c : UInt8} (eq : (Bytes.mk s.toUTF8).toList = [c]) :
    TextWire (reader short) [1, c] s := by
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [1]) (.last 1 (by decide)) (by decide) (by simp), by simp [reader]⟩

private theorem rootFields : FlatSchemaFields types (reader short) rootSpans root :=
  .root rfl rfl rfl (atSpan short 5 [1, 115] rfl rfl (text short (by decide +kernel)))
    (atSpan short 8 [4] rfl rfl (.int _ (.last 4 (by decide)) (by decide) (by decide)))

private theorem leafFields (b : Bool) :
    FlatSchemaFields types (reader short) (leafSpans (if b then 18 else 10)) (leaf (field b)) := by
  let s := if b then 18 else 10
  have typed : leaf (field b) = ⟨some (types [name b]).physical, none, some .optional, name b, none⟩ := by
    cases b <;> rfl
  rw [typed]
  refine .leaf true (atSpan short (s + 1) [typeByte b] rfl ?_ ?_) rfl
    (atSpan short (s + 3) [2] rfl ?_ (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan short (s + 5) [1, char b] rfl ?_ (text short (by cases b <;> decide +kernel))) rfl
  all_goals cases b <;> first
    | rfl
    | exact .int _ (VarintWire.single (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem columnFields (b : Bool) :
    FlatColumnFields types (reader short) (metadataSpans (if b then 60 else 35) 1) (chunk short b).metadata := by
  let s := if b then 60 else 35
  have codes : ListWire (reader short) .i32 (IntWire (reader short) .i32) [37, 0, 6] [0, 3] :=
    ⟨[37], [0, 6], rfl, .short rfl rfl (by decide), encodingWire, by decide +revert⟩
  have path : ListWire (reader short) .binary (TextWire (reader short)) [24, 1, char b] [name b] :=
    ⟨[24], [1, char b], rfl, .short rfl rfl (by simp),
      .cons (text short (by cases b <;> decide +kernel)) .nil, by simp [reader]⟩
  refine ⟨by cases b <;> rfl, atSpan short (s + 1) [typeByte b] rfl ?_ ?_,
    atSpan short (s + 3) [37, 0, 6] rfl ?_ codes, atSpan short (s + 7) [24, 1, char b] rfl ?_ path,
    atSpan short (s + 11) [if b then 2 else 0] rfl ?_ ?_, atSpan short (s + 13) [4] rfl ?_ ?_,
    atSpan short (s + 15) [word short b] rfl ?_ ?_, atSpan short (s + 17) [if b then 58 else 54] rfl ?_ ?_,
    atSpan short (s + 19) [if b then 62 else 8] rfl ?_ ?_, rfl, rfl, rfl, rfl⟩
  all_goals cases short <;> cases b <;> first
    | rfl
    | exact .int _ (VarintWire.single (by decide +kernel) (by decide +kernel)) (by decide) (by decide +kernel)

private theorem chunkFields (b : Bool) :
    FlatChunkFields types (reader short) (chunkSpans (if b then 57 else 32) (if b then 81 else 56)) (chunk short b) := by
  let s := if b then 57 else 32
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan short (s + 1) [0] rfl (by cases b <;> rfl) ?_,
    ?_, rfl, rfl, rfl, rfl⟩
  · change IntWire (reader short) .i64 [0] 0
    exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · refine ⟨s + 3, columnBytes short b, (footer short).drop (s + 24), 31, metadataSpans (s + 3) 1, ?_, ?_,
      rfl, columnIndex short 30 _ b, ?_, ?_⟩
    · cases b <;> rfl
    · rw [slice short]; cases b <;> rfl
    · cases b <;> decide +revert
    · cases b
      · exact columnFields short false
      · exact columnFields short true

private theorem groupFields : FlatGroupFields types (reader short) groupSpans (group short) := by
  refine ⟨?_, atSpan short 83 [108] rfl rfl ?_, atSpan short 85 [4] rfl rfl ?_, rfl, rfl⟩
  · exact ⟨31, 82, rfl, [44], _, (footer short).drop 82, _, .short rfl rfl (by decide), by decide +revert,
      chunksIndex short 29, .cons (chunkFields short false) (.cons (chunkFields short true) .nil), by rw [slice short]; rfl, rfl⟩
  all_goals exact .int _ (VarintWire.single (by decide +revert) (by decide +revert)) (by decide) (by decide +revert)

private theorem fileWire : FlatMetadataWire types (reader short) 0 88 (metadata short) := by
  refine ⟨31, footer short, [], fileSpans, rfl, fileIndex short, by decide +revert, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan short 1 [4] rfl rfl ?_, ?_, atSpan short 27 [4] rfl rfl ?_, ?_, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide +revert)
  · exact ⟨3, 26, rfl, [60], _, (footer short).drop 26, _, .short rfl rfl (by decide), by decide +revert, schemaIndex 31,
      .cons (rootFields short) (.cons (leafFields short false) (.cons (leafFields short true) .nil)), by rw [slice short]; rfl, rfl⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide +revert)
  · exact ⟨29, 87, rfl, [28], _, [0], _, .short rfl rfl (by decide), by decide +revert,
      .cons (groupIndex short 27) (by decide +revert) .nil, .cons (groupFields short) .nil, by rw [slice short]; rfl, rfl⟩

private theorem validFooter : Footer.FlatTypedValid types 60 2 (metadata short) where
  version := .inr rfl
  depthFits := by decide
  schema := Ordered.V2Plain.Examples.validFooter.schema
  rows := rfl
  groups := by
    intro g mem
    cases List.mem_singleton.mp mem
    refine ⟨by simp [group], by simp [group], rfl, ?_⟩
    cases short <;> simp [group, chunk, total, Ordered.V2Plain.Examples.chunk, Footer.ColumnBounds,
      Footer.OptionalInterval, Footer.DataInterval]

private def bFrame : Page.Frame := ⟨⟨6, 8, none, .dataV2 ⟨2, 1, 2, 0, 2, 0, true⟩⟩, ⟨31, 52⟩, ⟨52, 60⟩⟩

private theorem yFrames : Page.HeaderWire.ChunkFrames limits.column.framing (input short) ⟨4, 31⟩ [optionalFrame 4] :=
  optionalFrames 4 (by decide +kernel +revert) (by decide +kernel +revert)

private theorem bFrames : Page.HeaderWire.ChunkFrames limits.column.framing (input short) ⟨31, 60⟩ [bFrame] := by
  let hdr := headerBytes.set 5 16
  have h : Page.HeaderWire.sourceSlice (input short) 31 52 = hdr := by decide +kernel +revert
  refine ⟨by decide, by decide +kernel +revert, by decide, ?_⟩
  refine .cons ⟨⟨by decide, rfl, by decide, rfl, rfl, by decide⟩, ?_, by decide⟩ (.nil 60)
  change Page.HeaderWire.HeaderV2Wire {} (Page.HeaderWire.sourceSlice (input short) 31 52) bFrame.value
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

private theorem ySlots : Slots .uncompressed (input short) (optionalFrame 4) (.int32 .optional) [some (5 : Int32), none] := by
  refine ⟨_, .optional, .ofList [3, 1], [5, 0, 0, 0], rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · let run := Hybrid.Run.packed 1 [1]
    have mask := Hybrid.Wire.next (width := 1) (remaining := 2) (run := run)
      (by decide) (by unfold Hybrid.Run.Valid; decide) (by decide) .empty
    rw [show run.wire 1 ++ [] = [3, 1] by decide +kernel,
      show (run.values 1).take 2 ++ [] = [1, 0] by decide +kernel] at mask
    exact ⟨[1, 0], mask, rfl⟩
  · exact ⟨1, 2, 0, 2, some true, rfl, by decide, by decide, rfl, [5, 0, 0, 0], by decide +kernel +revert,
      rfl, rfl, .uncompressed, rfl, rfl⟩
  · exact ⟨[[5, 0, 0, 0]], rfl, .cons ⟨rfl, rfl⟩ .nil⟩

private theorem bSlots : Slots .snappy (input short) bFrame (.byteArray .optional) [none, some Bytes.empty] := by
  refine ⟨_, .optional, .ofList [3, 2], [0, 0, 0, 0], rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact ⟨[0, 1], Int32ByteArrayGroup.V2Plain.ByteArray.Examples.levels, rfl⟩
  · exact ⟨1, 2, 0, 2, some true, rfl, by decide, by decide, rfl, [4, 0, 0, 10, 1, 0], by decide +kernel +revert,
      rfl, rfl, .snappy, rfl, block⟩
  · refine ⟨rfl, ?_⟩
    change ∀ x ∈ [Bytes.empty], x.length < Plain.ByteArray.lengthLimit
    simp [Plain.ByteArray.lengthLimit]

private theorem fits (b : Bool) : Int32ByteArrayGroup.V2Plain.ChunkFits limits.column (group short) (chunk short b) :=
  ⟨by decide +revert, by simp [chunk, Ordered.V2Plain.Examples.chunk], by simp [chunk, Ordered.V2Plain.Examples.chunk],
    rfl, rfl, by decide +revert, by decide +revert⟩

private def fixture (short : Bool) : File limits where
  bytes := input short
  fileCap := by decide +kernel +revert
  footer := ⟨60, 148⟩
  metadata := metadata short
  types := types
  framed := by constructor <;> decide +kernel +revert
  wire := by
    rw [show Footer.footerLength (input short) = 88 by decide +kernel +revert]
    exact fileWire short
  validated := validFooter short
  schema := schema
  leaves := Ordered.V2Plain.Examples.mixed.leaves
  groups := [columns]
  ordered := by
    refine .cons ⟨rfl, ?_⟩ .nil
    intro i
    rcases ordinal i with rfl | rfl
    · refine ⟨chunk short false, rfl, rfl, fits short false, .uncompressed, ⟨4, 31⟩, [optionalFrame 4],
        [[some (5 : Int32), none]], rfl, by decide +kernel +revert, yFrames short,
        .cons ⟨ySlots short, ?_, ?_, trivial⟩ .nil, rfl⟩
      · intro _ eq; contradiction
      · unfold Int32ByteArrayGroup.V2Plain.PageFits; decide
    · refine ⟨chunk short true, rfl, rfl, fits short true, .snappy, ⟨31, 60⟩, [bFrame], [[none, some Bytes.empty]],
        rfl, by decide +kernel +revert, bFrames short, .cons ⟨bSlots short, ?_, ?_, ?_⟩ .nil, rfl⟩
      · intro _ eq; contradiction
      · unfold Int32ByteArrayGroup.V2Plain.PageFits; decide
      · change ∀ x ∈ [Bytes.empty], x.length ≤ 0
        simp

private def mixed := fixture false

private theorem mixedSizes : mixed.ExactSizes := by
  intro g mem c col
  cases List.mem_singleton.mp mem
  change c ∈ [chunk false false, chunk false true] at col
  rcases List.mem_cons.mp col with rfl | last
  · exact ⟨⟨4, 31⟩, [optionalFrame 4], by decide +kernel, yFrames false, by decide +kernel⟩
  · cases List.mem_singleton.mp last
    exact ⟨⟨31, 60⟩, [bFrame], by decide +kernel, bFrames false, by decide +kernel⟩

private theorem mixedLayout : mixed.LocalLayout := by
  refine ⟨mixedSizes, ?_, ?_⟩
  · intro g mem
    cases List.mem_singleton.mp mem
    unfold Layout.GroupTotals
    decide +kernel
  · refine ⟨[⟨4, 31⟩, ⟨31, 60⟩], ?_, ?_⟩
    · change Layout.spans 60 [group false] = _
      decide +kernel
    · unfold Layout.Separate
      decide

public theorem layout_boundary :
    ∃ (file : File limits) (g : Footer.RowGroup),
      file.bytes = source ∧ file.metadata.rowGroups = [g] ∧ file.LocalLayout ∧
      g.totalByteSize = 54 ∧ g.totalCompressedSize = none ∧
      Layout.GroupTotals { g with totalCompressedSize := some 56 } ∧
      ¬ Layout.GroupTotals { g with totalCompressedSize := some 55 } ∧
      ¬ Layout.GroupTotals { g with totalByteSize := 53 } ∧
      ¬ Layout.DisjointChunks file.footer.start [g, g] := by
  refine ⟨mixed, group false, rfl, rfl, mixedLayout, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold Layout.GroupTotals; decide +kernel
  · unfold Layout.GroupTotals; decide +kernel
  · unfold Layout.GroupTotals; decide +kernel
  · have loc : Layout.spans 60 [group false, group false] =
        some [⟨4, 31⟩, ⟨31, 60⟩, ⟨4, 31⟩, ⟨31, 60⟩] := by decide +kernel
    change ¬ Layout.DisjointChunks 60 _
    rw [Layout.disjoint_iff loc]
    unfold Layout.Separate
    decide

private theorem shortSize : ¬ (fixture true).ExactSizes := by
  intro sizes
  have bad := sizes (group true) List.mem_cons_self (chunk true true) (.tail _ List.mem_cons_self)
  have pos : Page.columnSpan 60 (chunk true true).metadata = some ⟨31, 60⟩ := by decide +kernel
  have wrong := (Sizes.expanded_iff pos (bFrames true)).mp bad
  change (26 : Int) = 27 at wrong
  contradiction

public theorem size_boundary :
    let incorrect := Bytes.ofList (source.toList.set 135 52)
    ∃ good bad : File limits, good.bytes = source ∧ good.ExactSizes ∧
      bad.bytes = incorrect ∧ bad.denote = good.denote ∧
      Ordered.Codec.readFile limits incorrect = .ok good.denote ∧
      ¬ ∃ other : File limits, other.bytes = incorrect ∧ other.ExactSizes := by
  have table (s : Bool) : (fixture s).denote = ⟨schema, [columns.toRows].flatten⟩ := rfl
  have same := (table true).trans (table false).symm
  have read := (fixture true).readFile_complete
  rw [same] at read
  refine ⟨mixed, fixture true, rfl, mixedSizes, rfl, same, read, ?_⟩
  rintro ⟨other, bytes, sizes⟩
  exact shortSize ((other.exactSizes_congr (fixture true) bytes).mp sizes)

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
  obtain ⟨_, _, read, written, recovered⟩ := mixed.layout_ipc mixedLayout q caps
  refine ⟨mixed.denote.rows, _, read, written, ?_, recovered⟩
  -- Only the length is borrowed from the codec-0 regression.
  obtain ⟨bytes, converted, size, _⟩ := Ordered.V2Plain.Examples.mixed_ipc
  rw [Ordered.V2Plain.Examples.mixed_reordered_convert] at converted
  change (emit output (Ordered.V2Plain.Binary.schema q) (mixed.groups.map (Ordered.V2Plain.Binary.batch q))).mapError
    RecursiveSchema.Tree.Physical.Rows.Events.ToIpc.Error.writer = .ok bytes at converted
  erw [written] at converted
  exact (congrArg KBytes.len (Except.ok.inj converted)).trans size

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.V2Plain.Mixed
