module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.ExampleBytes
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Fixed.Examples
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.File
import Silmaril.Semantics.Relational.Table.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Fixed.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Examples
open Page.HeaderWire ThriftCompact.Wire

open ByteStreamSplitPage.V2Float (Sections)
open ByteStreamSplitPage.V2Fixed (FrameSlots Lanes wrong_extent)

/-- Reuse the independent footer witness on the *same* original bytes,
including for the derivative whose second value section is too short. -/
private def input (bad : Bool) : Footer.Wire.Fixed.Source limits.snapshot .compatible where
  bytes := source bad
  footer := ⟨68, 245⟩
  metadata := metadata
  framed := by
    obtain ⟨src, bytes, span, _⟩ := (Footer.Wire.Fixed.Examples.checked bad).1
    rw [← bytes, ← span]
    exact src.framed
  wire := by
    obtain ⟨src, bytes, span, md⟩ := (Footer.Wire.Fixed.Examples.checked bad).1
    rw [← bytes, ← span, ← md]
    exact src.wire
  valid := by
    obtain ⟨src, _, span, md⟩ := (Footer.Wire.Fixed.Examples.checked bad).1
    rw [← span, ← md]
    exact src.valid

private theorem leaves (bad : Bool) :
    (input bad).metadata.schema.tail = List.ofFn (fun i => leaf (schema.kind i)) := by
  simp [input, metadata, schema, leaf, Footer.Wire.Fixed.Examples.leaf, FlatColumn.Layout.repetition]

private theorem compact (bad : Bool) : HeaderV2Wire {} (header bad) (frame false bad).value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 3), (2, .int .i32 (if bad then 0 else 1)), (3, .int .i32 3), (4, .int .i32 9),
     (5, .int .i32 2), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 8), (3, .int .i32 8), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 16 1 (by decide) <|
      FieldsWire.i32 0x15 16 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 6 1 (by decide) <|
          FieldsWire.i32 0x15 (if bad then 0 else 2) 1 (by cases bad <;> decide) <|
          FieldsWire.i32 0x15 6 1 (by decide) <|
          FieldsWire.i32 0x15 18 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    cases bad <;> exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

private theorem framed (b bad : Bool) :
    ChunkFrames limits.column.framing (source bad) ⟨offset b, offset b + 32⟩ [frame b (b && bad)] := by
  refine ⟨Nat.le_add_right .., ?_, Nat.le_refl _, .cons ⟨?_, ?_, Nat.le_refl _⟩ (.nil _)⟩
  · have size := (input bad).framed.stop
    change 245 + 8 = (source bad).length at size
    rw [← size]; cases b <;> decide
  · cases b <;> cases bad <;> constructor <;> decide
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    cases b <;> exact compact _

private theorem levels (bad : Bool) :
    Hybrid.Wire 1 3 [3, if bad then 7 else 5] [1, if bad then 1 else 0, 1] := by
  let run := Hybrid.Run.packed 1 [if bad then 7 else 5]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits 3 := by cases bad <;> decide
  have values : (run.values 1).take 3 = [1, if bad then 1 else 0, 1] := by
    cases bad <;> decide +kernel
  have wire : run.wire 1 = [3, if bad then 7 else 5] := by cases bad <;> decide +kernel
  simpa only [wire, values, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 3) valid fits (.empty : Hybrid.Wire 1 (3 - run.size) [] [])

private theorem sections (b bad : Bool) :
    Sections (pageLimits limits.column).page .optional (source bad) (frame b (b && bad))
      [true, b && bad, true] (raw b) := by
  refine ⟨.ofList [3, if b && bad then 7 else 5], .optional, false, ?_, ?_, rfl, ⟨_, levels _, ?_⟩, ?_⟩
  · cases b <;> cases bad <;> rfl
  · simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop]
    change sourceSlice (source bad) (offset b + 24) (offset b + 32) = _
    simp only [sourceSlice, source, Bytes.toList_ofList]
    cases b <;> rfl
  · cases b <;> cases bad <;> rfl
  · cases b <;> cases bad <;> decide

private theorem laneOrder (b : Bool) : Lanes 3 (raw b) ((slots b).filterMap id) := by
  unfold Lanes
  cases b <;> decide +kernel

private theorem page (b bad : Bool) (ok : (b && bad) = false) :
    FrameSlots 3 (pageLimits limits.column) .optional (source bad) (frame b false) (slots b) := by
  have body := sections b bad
  rw [ok] at body
  exact ⟨⟨raw b, body, laneOrder b⟩, by decide, by cases b <;> decide, by cases b <;> decide⟩

private theorem ordered (b bad : Bool) (ok : (b && bad) = false) :
    GroupWire limits (source bad) schema (rg b) (batch b) := by
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  intro i
  have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  refine ⟨chunk b, by rw [zero]; rfl, (Footer.Wire.Fixed.Examples.columns b).2.2.1,
    Int.le_refl _, Int.le_refl _, Nat.le_refl _, rfl, [frame b false], [slots b], ?_,
    .cons (page b bad ok) .nil, by simp [chunk], rfl⟩
  have chain := framed b bad
  rw [ok] at chain
  cases b <;> exact chain

private def writer : File limits .compatible where
  toSource := input false
  schema := schema
  leaves := leaves false
  groups := [batch false, batch true]
  ordered := .cons (ordered false false rfl) (.cons (ordered true false rfl) .nil)

public theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧
      ∃ h : f.schema = schema, h ▸ f.groups = [batch false, batch true]) ∧
      readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ := by
  exact ⟨⟨writer, rfl, rfl, rfl, rfl⟩, writer.readAll_eos.1⟩

public theorem outside_strict (f : File limits) : f.bytes ≠ source false := by
  exact Footer.Wire.Fixed.Examples.outside_strict f.toSource

public theorem short_cells :
    readAll {limits with maxGroupCells := 2} schema (source false) =
      .ok ⟨schema, ⟨[], .readError (.decode 0 .cells)⟩⟩ := by
  obtain ⟨s, checked, _, _, md, bs, binds, _, _⟩ := writer.read_columns
  obtain ⟨count, found⟩ := Snapshot.check_groups checked
  rw [md] at count found
  have at_ : s.groupAt 0 = some (rg false) := found 0
  change s.groupCount = 2 at count
  change Snapshot.check limits.snapshot (source false) = .ok s at checked
  change bindLeaves s schema = .ok bs at binds
  have bad : group (schema := schema) {limits with maxGroupCells := 2} bs 0 (rg false) = .error .cells := rfl
  simp only [readAll, checked, binds, Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, count, show List.range 2 = [0,1] from rfl, Reader.denoteGroups,
    Snapshot.Checked.readGroup, at_, bad]

public theorem later_frame :
    Page.HeaderWire.ChunkFrames limits.column.framing (source true) ⟨36, 68⟩ [frame true true] ∧
    ByteStreamSplitPage.V2Float.Sections (pageLimits limits.column).page .optional
      (source true) (frame true true) [true, true, true] (raw true) ∧
    (raw true).length = 6 :=
  ⟨framed true true, sections true true, rfl⟩

private theorem bad_page (e : Footer.SchemaElement) (field : ByteStreamSplitPage.V2Fixed.Leaf e .optional 3) :
    decodePage limits.column .optional e (chunk true).metadata (frame true true).value
      (FlatColumn.frameBody (source true) (frame true true)) = .error (.split (.scalar .truncated)) := by
  obtain ⟨a, params, failure⟩ := wrong_extent (l := pageLimits limits.column) field
    later_frame.2.1 (by decide) (by decide) (by decide) (by decide)
  change ByteStreamSplitPage.decode e .fixedLenByteArray a (pageLimits limits.column)
    (FlatColumn.frameBody (source true) (frame true true)) = .error (.scalar .truncated) at failure
  change FlatColumn.pageParameters .optional 0 (frame true true).value = some a at params
  simp [decodePage, chunk, params, failure, Except.mapError, bind, Except.bind]

private theorem bad_column {s : Snapshot.Checked} (b : FlatColumn.Binding s ⟨"f", .fixedLenByteArray, .optional⟩)
    (field : ByteStreamSplitPage.V2Fixed.Leaf b.leaf .optional 3)
    (ordinal : b.columnOrdinal = 0) (src : s.bytes = source true) (start : s.footer.start = 68)
    (at_ : s.groupAt 1 = some (rg true)) :
    FlatColumn.readColumn b limits.column policy (decodePage limits.column .optional) 1 =
      .error (.page 1 0 "f" 0 36 (.decode (.split (.scalar .truncated)))) := by
  have locate : FlatColumn.locateChunk .uncompressed limits.column policy ⟨"f", .fixedLenByteArray, .optional⟩
      b.leaf (rg true) (chunk true).metadata 68 = .ok ⟨36, 68⟩ := by
    unfold FlatColumn.locateChunk
    rw [b.leafName]
    rfl
  have read : Page.readChunk limits.column.framing (source true) ⟨36, 68⟩ = .ok [frame true true] :=
    Page.HeaderWire.readChunk_wire later_frame.1
  have admit : FlatColumn.admitPage (ε := DecodeError) .uncompressed limits.column policy
      .optional (frame true true).value = .ok () := rfl
  have run : FlatColumn.runPage .uncompressed limits.column (decodePage limits.column .optional)
      b.leaf (chunk true).metadata (source true) (frame true true) =
        .error (.decode (.split (.scalar .truncated))) := by
    simp [FlatColumn.runPage, FlatColumn.pageChecksum, bad_page b.leaf field, Except.mapError, bind, Except.bind]
  simp only [FlatColumn.readColumn, FlatColumn.readColumnFor, at_, ordinal, src, start,
    show ¬ limits.column.maxRows < (rg true).numRows.toNat by decide, ↓reduceIte,
    show (rg true).columns[0]? = some (chunk true) from rfl, locate, read, Except.mapError, bind, Except.bind]
  simp [admit, run, show FlatColumn.pageSlots (frame true true).value = (rg true).numRows.toNat from rfl]
  rfl

public theorem later_error :
    readAll limits schema (source true) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "f" 0 36 (.decode (.split (.scalar .truncated))))))⟩⟩ := by
  obtain ⟨s, checked, src, extent, md, bs, binds, orig⟩ := openLeaves (input true) schema (leaves true)
  change Snapshot.check (Failure := Error) limits.snapshot (source true) = .ok s at checked
  change s.bytes = source true at src
  have field (i : Fin schema.width) : ByteStreamSplitPage.V2Fixed.Leaf (bs i).leaf .optional 3 := by
    rw [(orig i).2]
    exact matched (input true) schema (leaves true) i
  obtain ⟨count, found⟩ := Snapshot.check_groups checked
  rw [md] at count found
  change s.groupCount = 2 at count
  have first : s.groupAt 0 = some (rg false) := found 0
  have second : s.groupAt 1 = some (rg true) := found 1
  have good : group limits bs 0 (rg false) = .ok (batch false).toRows := by
    obtain ⟨rows, cells, cols⟩ := ordered false true rfl
    apply assemble bs 0 _ _ rows cells
    intro i
    obtain ⟨c, loc, w⟩ := cols i
    have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have eq : c = chunk false := by rw [zero] at loc; exact Option.some.inj loc.symm
    subst c
    have fits : Footer.ColumnBounds s.footer.start (chunk false) := by
      rw [extent]
      exact ((input true).valid.groups (rg false) (by simp [input, metadata])).2.2.2 _ (by simp [rg])
    rw [← (orig i).1] at loc
    exact (column (bs i) (field i) first loc rfl rfl fits (src ▸ w)).1
  have bad : group limits bs 1 (rg true) =
      .error (.column (.page 1 0 "f" 0 36 (.decode (.split (.scalar .truncated))))) := by
    have col := bad_column (bs (0 : Fin 1)) (field (0 : Fin 1)) (orig (0 : Fin 1)).1 src (congrArg Footer.Span.start extent) second
    simp only [group, show ¬ limits.maxGroupCells < (rg true).numRows.toNat * schema.width by decide, ↓reduceIte]
    simp only [schema, WholeFile.Ordered.sequenceFin, Except.mapError, bind, Except.bind]
    erw [col]
  simp only [readAll, checked, binds, Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, count, show List.range 2 = [0,1] from rfl, Reader.denoteGroups,
    Snapshot.Checked.readGroup, first, second, good, bad,
    show (batch false).rowCount = (rg false).numRows.toNat from rfl]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitFixed.Fixture
