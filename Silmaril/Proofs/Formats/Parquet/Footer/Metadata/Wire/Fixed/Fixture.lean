module

public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.ExampleBytes
public import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Thms
import all Silmaril.Formats.Parquet.Footer.Metadata.Examples
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

/-! Absolute field spans relative to the writer's footer. The statistics
and column order each consume their complete nested Compact payload. -/

namespace Silmaril.Proofs.Formats.Parquet.Footer.Wire.Fixed.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet ThriftCompact ThriftCompact.Wire Footer.Wire
open Silmaril.Formats.Parquet.Footer.Wire.Fixed.Examples
open Silmaril.Formats.Parquet.Footer.Wire.Fixed
open FlatColumn.Expanded.OrderedInt32.Examples (shortInt singlePath chunkSpans chunkWire)

def reader : Traversal.Reader := ⟨.ofList footer, {}, .canonical⟩

def rootSpans : List Traversal.Field :=
  [⟨3, .payload .i32, 5, 6⟩, ⟨4, .payload .binary, 7, 14⟩, ⟨5, .payload .i32, 15, 16⟩]
def leafSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 18, 19⟩, ⟨2, .payload .i32, 20, 21⟩,
   ⟨3, .payload .i32, 22, 23⟩, ⟨4, .payload .binary, 24, 26⟩]
/-- Each original group occupies 53 Compact bytes. -/
def shift (later : Bool) : Nat := if later then 55 else 2

def columnSpans (k : Nat) : List Traversal.Field :=
  [⟨1, .payload .i32, k + 35, k + 36⟩, ⟨2, .payload .list, k + 37, k + 40⟩, ⟨3, .payload .list, k + 41, k + 44⟩,
   ⟨4, .payload .i32, k + 45, k + 46⟩, ⟨5, .payload .i64, k + 47, k + 48⟩, ⟨6, .payload .i64, k + 49, k + 50⟩,
   ⟨7, .payload .i64, k + 51, k + 52⟩, ⟨9, .payload .i64, k + 53, k + 54⟩, ⟨13, .payload .list, k + 55, k + 63⟩,
   ⟨16, .payload .struct, k + 64, k + 71⟩]
def groupSpans (k : Nat) : List Traversal.Field :=
  [⟨1, .payload .list, k + 30, k + 73⟩, ⟨2, .payload .i64, k + 74, k + 75⟩, ⟨3, .payload .i64, k + 76, k + 77⟩,
   ⟨5, .payload .i64, k + 78, k + 79⟩, ⟨6, .payload .i64, k + 80, k + 81⟩]
def fileSpans : List Traversal.Field :=
  [⟨1, .payload .i32, 1, 2⟩, ⟨2, .payload .list, 3, 27⟩, ⟨3, .payload .i64, 28, 29⟩,
   ⟨4, .payload .list, 30, 137⟩, ⟨6, .payload .binary, 138, 171⟩, ⟨7, .payload .list, 172, 176⟩]

private theorem binary {d : Nat} {prev id : Int} {head : UInt8}
    (h : FieldHeaderWire .canonical prev [head] id 8) (n : UInt8) (bs : List UInt8)
    (eq : n.toNat = bs.length) (short : bs.length < 128) :
    FieldWire .canonical reader.limits d prev id [head] (n :: bs) (.payload .binary) := by
  refine .value (v := .binary bs) h (.binary (lengthBytes := [n]) (VarintWire.single eq short)
    (by simp) (by omega)) ?_
  change bs.length ≤ reader.limits.maxBinaryBytes
  exact Nat.le_trans (Nat.le_of_lt short) (by decide)

theorem rootIndex (d : Nat) :
    IndexedFieldsWire .canonical reader.limits d 0 4
      [53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0] rootSpans :=
  .field (shortInt 0 3 .i32 0 53 0 3 (by decide)) <|
    .field (binary (head := 24) (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
      6 [115, 99, 104, 101, 109, 97] rfl (by decide)) <| .field (shortInt 4 5 .i32 1 21 2 1 (by decide)) .stop

theorem schemaIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 1) 4 ((footer.drop 4).take 23) [rootSpans, leafSpans] := by
  refine .cons (bytes := [53, 0, 24, 6, 115, 99, 104, 101, 109, 97, 21, 2, 0]) ?_ (by decide)
    (.cons (bytes := [21, 14, 21, 6, 21, 2, 24, 1, 102, 0]) ?_ (by decide) .nil)
  · exact rootIndex d
  · exact .field (shortInt 0 1 .i32 7 21 14 1 (by decide)) <| .field (shortInt 1 2 .i32 3 21 6 1 (by decide)) <|
      .field (shortInt 2 3 .i32 1 21 2 1 (by decide)) <|
      .field (binary (head := 24) (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
        1 [102] rfl (by decide)) .stop

theorem codes : ItemsWire (IntWire reader .i32) [6, 18] [3, 9] := by
  refine .cons (bytes := [6]) ?_ (.cons (bytes := [18]) ?_ .nil)
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem encodings (d : Nat) :
    FieldWire .canonical reader.limits (d + 1) 1 2 [25] [37, 6, 18] (.payload .list) := by
  refine .list (listHeader := [37]) (body := [6, 18]) (type := .i32) (xs := [.int .i32 3, .int .i32 9])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) ?_ (by decide) (by simp [Value.fieldType, Value.Fits])
  exact ItemsWire.map (Value.int .i32) codes

private theorem encodingStats (d k : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 1) (k + 56) [21, 0, 21, 18, 21, 2, 0]
      [[⟨1, .payload .i32, k + 57, k + 58⟩, ⟨2, .payload .i32, k + 59, k + 60⟩, ⟨3, .payload .i32, k + 61, k + 62⟩]] :=
  .cons (bytes := [21, 0, 21, 18, 21, 2, 0])
    (.field (shortInt 0 1 .i32 0 21 0 1 (by decide)) <| .field (shortInt 1 2 .i32 9 21 18 1 (by decide)) <|
      .field (shortInt 2 3 .i32 1 21 2 1 (by decide)) .stop) (by change 3 ≤ reader.limits.maxStructFields; decide) .nil

private theorem sizeStats (d k : Nat) :
    IndexedFieldsWire .canonical reader.limits (d + 1) 0 (k + 64) [41, 6, 25, 38, 2, 4, 0]
      [⟨2, .payload .list, k + 65, k + 66⟩, ⟨3, .payload .list, k + 67, k + 70⟩] := by
  refine .field (.list (header := [41]) (listHeader := [6]) (body := []) (type := .i64) (xs := [])
    (FieldHeaderWire.single (delta := 2) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) .nil (by decide) (by simp)) ?_
  refine .field (.list (header := [25]) (listHeader := [38]) (body := [2, 4]) (type := .i64)
    (xs := [.int .i64 1, .int .i64 2])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) ?_ (by decide) (by simp [Value.fieldType, Value.Fits])) .stop
  refine .cons (bytes := [2]) ?_ (.cons (bytes := [4]) ?_ .nil)
  all_goals exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

theorem columnIndex (d k : Nat) (later : Bool) :
    IndexedFieldsWire .canonical reader.limits (d + 2) 0 (k + 34) (columnBytes later) (columnSpans k) := by
  refine .field (shortInt 0 1 .i32 7 21 14 1 (by decide)) <|
    .field (encodings (d + 1)) <| .field (singlePath (d + 1) 102) <|
    .field (shortInt 3 4 .i32 0 21 0 1 (by decide)) <| .field (shortInt 4 5 .i64 3 22 6 1 (by decide)) <|
    .field (shortInt 5 6 .i64 32 22 64 1 (by decide)) <| .field (shortInt 6 7 .i64 32 22 64 1 (by decide)) <|
    .field (shortInt 7 9 .i64 (offset later) 38 (offsetCode later) 2 (by cases later <;> decide)) ?_
  refine .cons (.structList (header := [73]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 4) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by change 1 < 15; decide)) (encodingStats d k) (by change 1 ≤ reader.limits.maxCollectionSize; decide)) ?_
  exact .cons (.struct (header := [60])
    (FieldHeaderWire.single (delta := 3) rfl (by decide) (by decide) rfl (by decide))
    (sizeStats d k) (by change 2 ≤ reader.limits.maxStructFields; decide)) .stop

theorem chunksIndex (d k : Nat) (later : Bool) :
    IndexedStructsWire .canonical reader.limits (d + 4) (k + 31) ([38, 0, 28] ++ columnBytes later ++ [0])
      [chunkSpans (k + 31) (k + 72)] :=
  .cons (bytes := [38, 0, 28] ++ columnBytes later ++ [0])
    (chunkWire (k + 31) (columnIndex d k later) (by change 10 ≤ reader.limits.maxStructFields; decide))
    (by change 2 ≤ reader.limits.maxStructFields; decide) .nil

private theorem groupIndex (d k : Nat) (later : Bool) :
    IndexedFieldsWire .canonical reader.limits (d + 5) 0 (k + 29) (groupBytes later) (groupSpans k) := by
  refine .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by change 1 < 15; decide)) (chunksIndex d k later) (by change 1 ≤ reader.limits.maxCollectionSize; decide)) ?_
  exact .field (shortInt 1 2 .i64 32 22 64 1 (by decide)) <|
    .field (shortInt 2 3 .i64 3 22 6 1 (by decide)) <|
    .field (shortInt 3 5 .i64 (offset later) 38 (offsetCode later) 2 (by cases later <;> decide)) <|
    .field (shortInt 5 6 .i64 32 22 64 1 (by decide)) .stop

theorem groupsIndex (d : Nat) :
    IndexedStructsWire .canonical reader.limits (d + 6) 31 (groupBytes false ++ groupBytes true)
      [groupSpans 2, groupSpans 55] :=
  .cons (bytes := groupBytes false) (groupIndex d 2 false) (by decide)
    (.cons (bytes := groupBytes true) (groupIndex d 55 true) (by decide) .nil)

private theorem orders :
    IndexedStructsWire .canonical reader.limits 30 173 [28, 0, 0] [[⟨1, .payload .struct, 174, 175⟩]] :=
  .cons (bytes := [28, 0, 0]) (.cons (.struct (header := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    .stop (by decide)) .stop) (by decide) .nil

set_option maxRecDepth 4096 in
theorem fileIndex : IndexedFieldsWire .canonical reader.limits 31 0 0 footer fileSpans := by
  refine .field (shortInt 0 1 .i32 2 21 4 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (schemaIndex 29) (by decide)) ?_
  refine .field (shortInt 2 3 .i64 6 22 12 1 (by decide)) ?_
  refine .cons (.structList (header := [25]) (listHeader := [44])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) (groupsIndex 24) (by decide)) ?_
  refine .field (binary (head := 40) (FieldHeaderWire.single (delta := 2) rfl (by decide) (by decide) rfl (by decide))
    32 creatorBytes rfl (by decide)) ?_
  exact .cons (.structList (header := [25]) (listHeader := [28])
    (FieldHeaderWire.single (delta := 1) rfl (by decide) (by decide) rfl (by decide))
    (.short rfl rfl (by decide)) orders (by decide)) .stop

private theorem slice : reader.source.toList = footer := by simp [reader]

private theorem atSpan {α : Type} {spans : List Traversal.Field} {id : Int} {type : ValueType}
    {wire : List UInt8 → α → Prop} {value : α} (s : Nat) (bytes : List UInt8)
    (pos : spans.filter (·.id == id) = [⟨id, .payload type, s, s + bytes.length⟩])
    (data : footer.drop s = bytes ++ footer.drop (s + bytes.length))
    (body : wire bytes value) : FieldAt reader spans id type wire value :=
  ⟨s, bytes, _, pos, by rw [slice]; exact data, body⟩

private theorem text {s : String} {len : UInt8} {bs : List UInt8}
    (eq : (Bytes.mk s.toUTF8).toList = bs) (n : len.toNat = bs.length) (small : bs.length < 128) :
    TextWire reader (len :: bs) s := by
  simp only [TextWire, eq]
  exact ⟨.binary (lengthBytes := [len]) (VarintWire.single n small) (by simp) (by omega),
    Nat.le_trans (Nat.le_of_lt small) (by decide)⟩

private theorem rootFields : SchemaFields reader rootSpans root :=
  .root rfl <| .requiredRoot rfl rfl rfl
    (atSpan 5 [0] rfl rfl (.int _ (.last 0 (by decide)) (by decide) (by decide)))
    (atSpan 7 [6, 115, 99, 104, 101, 109, 97] rfl rfl (text (by decide +kernel) rfl (by decide)))
    (atSpan 15 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))

private theorem leafFields : SchemaFields reader leafSpans leaf :=
  .leaf true (atSpan 18 [14] rfl rfl (.int _ (.last 14 (by decide)) (by decide) (by decide)))
    (atSpan 20 [6] rfl rfl (.int _ (.last 6 (by decide)) (by decide) (by decide)))
    (atSpan 22 [2] rfl rfl (.int _ (.last 2 (by decide)) (by decide) (by decide)))
    (atSpan 24 [1, 102] rfl rfl (text (by decide +kernel) rfl (by decide))) rfl

private theorem columnFields (b : Bool) :
    ColumnFields reader (columnSpans (shift b)) (chunk b).metadata := by
  let k := shift b
  have codeList : ListWire reader .i32 (IntWire reader .i32) [37, 6, 18] [3, 9] :=
    ⟨[37], [6, 18], rfl, .short rfl rfl (by decide), codes, by decide⟩
  have path : ListWire reader .binary (TextWire reader) [24, 1, 102] ["f"] :=
    ⟨[24], [1, 102], rfl, .short rfl rfl (by decide),
      .cons (bytes := [1, 102]) (text (s := "f") (by decide +kernel) rfl (by decide)) .nil, by decide⟩
  refine ⟨rfl, atSpan (k + 35) [14] rfl ?_ ?_, atSpan (k + 37) [37, 6, 18] rfl ?_ codeList,
    atSpan (k + 41) [24, 1, 102] rfl ?_ path, atSpan (k + 45) [0] rfl ?_ ?_, atSpan (k + 47) [6] rfl ?_ ?_,
    atSpan (k + 49) [64] rfl ?_ ?_, atSpan (k + 51) [64] rfl ?_ ?_,
    atSpan (k + 53) [offsetCode b] rfl ?_ ?_, rfl, rfl, rfl, rfl⟩
  all_goals cases b <;> first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

private theorem chunkFields (b : Bool) :
    ChunkFields reader (chunkSpans (shift b + 31) (shift b + 72)) (chunk b) := by
  let k := shift b
  refine ⟨by simp [chunkSpans], .inl rfl, atSpan (k + 32) [0] rfl (by cases b <;> rfl) ?_, ?_, rfl, rfl, rfl, rfl⟩
  · cases b <;> exact .int _ (.last 0 (by decide)) (by decide) (by decide)
  · exact ⟨k + 34, columnBytes b, footer.drop (k + 72), 31, columnSpans k, rfl,
      by rw [slice]; cases b <;> rfl, rfl, columnIndex 29 k b, by change 10 ≤ reader.limits.maxStructFields; decide,
      columnFields b⟩

private theorem groupFields (b : Bool) :
    GroupFields reader (groupSpans (shift b)) (rg b) := by
  let k := shift b
  refine ⟨?_, atSpan (k + 74) [64] rfl ?_ ?_, atSpan (k + 76) [6] rfl ?_ ?_,
    atSpan (k + 78) [offsetCode b] rfl ?_ ?_, atSpan (k + 80) [64] rfl ?_ ?_⟩
  · exact ⟨k + 30, k + 73, rfl, [28], _, footer.drop (k + 73), _, .short rfl rfl (by change 1 < 15; decide),
      by change 1 ≤ reader.limits.maxCollectionSize; decide, chunksIndex 28 k b, .cons (chunkFields b) .nil,
      by rw [slice]; cases b <;> rfl, rfl⟩
  all_goals cases b <;> first | rfl | exact .int _ (VarintWire.single (by decide) (by decide)) (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem payload (second : Bool) : Footer.fileBytes (source second) 68 245 = Bytes.ofList footer := by
  apply Bytes.ext
  simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  change ((source second).toList.drop 68).take 177 = (Bytes.ofList footer).toList
  simp only [source, Bytes.toList_ofList]
  rfl

set_option maxRecDepth 4096 in
public theorem fileWire (second : Bool) : MetadataWire .compatible
    ⟨Footer.fileBytes (source second) 68 245, {}, .canonical⟩ 0 177 metadata := by
  rw [payload]
  change MetadataWire .compatible reader 0 177 metadata
  refine ⟨by simp, 31, footer, [], fileSpans, rfl, fileIndex, by decide, by simp [slice], rfl, ?_⟩
  refine ⟨by simp [fileSpans], atSpan 1 [4] rfl rfl ?_, ?_, atSpan 28 [12] rfl rfl ?_, ?_, ?_⟩
  · exact .int _ (.last 4 (by decide)) (by decide) (by decide)
  · exact ⟨3, 27, rfl, [44], _, footer.drop 27, _, .short rfl rfl (by decide), by decide, schemaIndex 31,
      .cons rootFields (.cons leafFields .nil), by rw [slice]; rfl, rfl⟩
  · exact .int _ (.last 12 (by decide)) (by decide) (by decide)
  · exact ⟨30, 137, rfl, [44], _, footer.drop 137, _, .short rfl rfl (by decide), by decide, groupsIndex 26,
      .cons (groupFields false) (.cons (groupFields true) .nil), by rw [slice]; rfl, rfl⟩
  · exact atSpan 138 (32 :: creatorBytes) rfl rfl (text (by decide +kernel) rfl (by decide))

set_option maxRecDepth 4096 in
public theorem fileFramed (a : Bool) : Footer.Framed 177 (source a) ⟨68, 245⟩ := by
  have size : (source a).length = 253 := by rw [source, Bytes.length_ofList]; rfl
  have bytes (i j : Nat) : (Footer.fileBytes (source a) i j).toList =
      ((source a).toList.drop i).take (j - i) := by
    simp only [Footer.fileBytes, Bytes.toList, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop]
  have len : Footer.footerLength (source a) = 177 := by
    rw [Footer.footerLength, size, bytes, source, Bytes.toList_ofList]
    change KBytes.leVal [177, 0, 0, 0] = 177
    decide +kernel
  refine ⟨?_, ?_, by decide, by decide, size.symm, len.symm, by omega⟩
  · apply Bytes.ext
    rw [bytes, source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl
  · apply Bytes.ext
    rw [size, bytes, source, Bytes.toList_ofList, Footer.magic, Bytes.toList_ofList]
    rfl

private theorem originalLeaf : ByteStreamSplitPage.V2Fixed.Leaf leaf .optional 3 :=
  ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩

private theorem valid : Valid 68 32 metadata where
  version := .inr rfl
  depthFits := by decide
  schema := by
    refine ⟨_, _, rfl, rfl, rfl, .inr rfl, rfl, by decide, by decide, ?_⟩
    intro e h
    cases List.mem_singleton.mp h
    exact ⟨.optional, 3, originalLeaf⟩
  rows := rfl
  groups := by
    intro g mem
    simp only [metadata, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> refine ⟨by decide, by decide, rfl, ?_⟩
    all_goals simp [rg, chunk, offset, Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

private def witness (bad : Bool) : Source limits .compatible where
  bytes := source bad
  footer := ⟨68, 245⟩
  metadata := metadata
  framed := fileFramed bad
  wire := by
    rw [show Footer.footerLength (source bad) = 177 from (fileFramed bad).width.symm]
    exact fileWire bad
  valid := valid

public theorem checked (bad : Bool) :
    (∃ f : Source limits .compatible, f.bytes = source bad ∧ f.footer = ⟨68, 245⟩ ∧ f.metadata = metadata) ∧
    ∃ s, Snapshot.check (Failure := Unit) limits (source bad) = .ok s ∧
      s.footer = ⟨68, 245⟩ ∧ s.metadata = metadata ∧ s.groupCount = 2 ∧
      s.groupAt 0 = some (rg false) ∧ s.groupAt 1 = some (rg true) ∧
      ∃ b, FlatColumn.bindColumn s ⟨"f", .fixedLenByteArray, .optional⟩ = .ok b ∧
        b.columnOrdinal = 0 ∧ b.leaf = leaf ∧
        ByteStreamSplitPage.selectKind b.leaf .fixedLenByteArray = .ok (.fixedLenBytes 3) := by
  obtain ⟨s, ok, _, pos, md, count, groups, bind⟩ := (witness bad).open_bind (Failure := Unit)
  obtain ⟨b, found, i, field, _, selected⟩ := bind 0 leaf .optional 3 rfl originalLeaf
  exact ⟨⟨witness bad, rfl, rfl, rfl⟩, s, ok, pos, md, count, groups 0, groups 1, b, found, i, field, selected⟩

public theorem outside_strict (f : Source limits .strict) : f.bytes ≠ source false := by
  intro same
  have read := f.footer_read
  rw [same, show Footer.readFooter limits.footer (source false) = _ from (witness false).footer_read] at read
  have eq := congrArg Prod.snd (Except.ok.inj read)
  have omitted := f.wire.1 rfl
  change metadata = f.metadata at eq
  rw [← eq] at omitted
  cases omitted

public theorem columns (later : Bool) :
    let j := if later then 1 else 0
    let c := chunk later
    metadata.rowGroups[j]? = some (rg later) ∧ (rg later).columns[0]? = some c ∧
      Split (rg later) c.metadata ∧ c.metadata.numValues = 3 ∧
      Page.columnSpan 68 c.metadata = some ⟨offset later, offset later + 32⟩ := by
  intro j c
  have group : metadata.rowGroups[j]? = some (rg later) := by cases later <;> rfl
  have profile : Split (rg later) c.metadata := ⟨rfl, rfl, by simp [c, chunk], by simp [c, chunk], rfl, rfl⟩
  obtain ⟨x, loc, _, _, bounds⟩ := (witness false).column_at group (i := 0) (e := leaf) rfl
  change some c = some x at loc
  cases Option.some.inj loc
  refine ⟨group, rfl, profile, rfl, ?_⟩
  have got := (profile.span bounds).2
  cases later <;> exact got

public theorem heterogeneous (a b : Nat) :
    ((twoLeaves[1]?).bind (·.typeLength) = some (a : Int) ∧
      (twoLeaves[2]?).bind (·.typeLength) = some (b : Int)) ↔ a = 3 ∧ b = 7 := by
  have second : ByteStreamSplitPage.V2Fixed.Leaf neighbor .required 7 :=
    ⟨rfl, rfl, rfl, rfl, by decide, by decide⟩
  exact and_congr (width_at (schema := twoLeaves) (i := 0) rfl originalLeaf a)
    (width_at (schema := twoLeaves) (i := 1) rfl second b)

end Silmaril.Proofs.Formats.Parquet.Footer.Wire.Fixed.Fixture
