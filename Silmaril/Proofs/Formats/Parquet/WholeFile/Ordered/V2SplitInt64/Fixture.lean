module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Footer
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.File
import Silmaril.Formats.Parquet.Snapshot.Footer.Thms
import Silmaril.Semantics.Relational.Table.Thms
import Silmaril.Formats.Parquet.ByteStreamSplitPage.V2Int64.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import Silmaril.Prelude.Bytes.Digits.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Examples
open Page.HeaderWire ThriftCompact.Wire

open ByteStreamSplitPage.V2Float (Sections)
open ByteStreamSplitPage.V2Int64 (FrameSlots Lanes wrong_extent)

private theorem compact (bad : Bool) : HeaderV2Wire {} (header bad) (frame false bad).value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 3), (2, .int .i32 (if bad then 0 else 1)), (3, .int .i32 3), (4, .int .i32 9),
     (5, .int .i32 2), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 18), (3, .int .i32 18), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 36 1 (by decide) <|
      FieldsWire.i32 0x15 36 1 (by decide) <|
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
    ChunkFrames limits.column.framing (source bad) ⟨offset b, offset b + 42⟩ [frame b (b && bad)] := by
  refine ⟨Nat.le_add_right .., ?_, Nat.le_refl _, .cons ⟨?_, ?_, Nat.le_refl _⟩ (.nil _)⟩
  · rw [← (fileFramed bad).stop]; cases b <;> decide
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
    change sourceSlice (source bad) (offset b + 24) (offset b + 42) = _
    simp only [sourceSlice, source, Bytes.toList_ofList]
    cases b <;> rfl
  · cases b <;> cases bad <;> rfl
  · cases b <;> cases bad <;> decide

private theorem laneOrder (b : Bool) : Lanes (raw b) ((slots b).filterMap id) := by
  let words := (((slots b).filterMap id).map Int64.toUInt64).map Plain.writeUInt64Word
  have index : ∀ i : Fin 2, ∀ j : Fin 8, words[i.val][j.val]? = (raw b)[j.val * 2 + i.val]? := by
    cases b <;> decide +kernel
  refine ⟨by cases b <;> decide, List.length_map .., ?_, ?_⟩
  · intro i hi
    rw [List.getElem_map, Plain.writeUInt64Word, KBytes.length_unpack]
  · intro i hi j hj
    rw [Bytes.toList_ofList]
    exact index ⟨i, hi⟩ ⟨j, hj⟩

private theorem page (b bad : Bool) (ok : (b && bad) = false) :
    FrameSlots (pageLimits limits.column) .optional (source bad) (frame b false) (slots b) := by
  have body := sections b bad
  rw [ok] at body
  exact ⟨⟨raw b, body, laneOrder b⟩, by decide, by cases b <;> decide, by cases b <;> decide⟩

private theorem ordered (b bad : Bool) (ok : (b && bad) = false) :
    GroupWire limits (source bad) schema (rg b) (batch b) := by
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  intro i
  have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  refine ⟨chunk b, by rw [zero]; rfl, rfl, rfl, by simp [chunk], by simp [chunk], rfl, rfl,
    Int.le_refl _, Int.le_refl _, Nat.le_refl _, rfl, [frame b false], [slots b], ?_,
    .cons (page b bad ok) .nil, rfl⟩
  have chain := framed b bad
  rw [ok] at chain
  cases b <;> exact chain

private theorem valid : Footer.FlatTypedValid (fun _ => .int64) 88 32 metadata where
  version := .inr rfl
  depthFits := by decide
  schema := by
    refine ⟨_, _, rfl, rfl, rfl, .inr rfl, rfl, by decide, by decide, ?_⟩
    simp [leaf, FlatColumn.Layout.repetition]
  rows := rfl
  groups := by
    intro g mem
    simp only [metadata, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> refine ⟨by decide, by decide, rfl, ?_⟩
    all_goals simp [rg, chunk, offset, Footer.ColumnBounds, Footer.OptionalInterval, Footer.DataInterval]

private def writer : File limits .compatible where
  bytes := source false
  footer := ⟨88, 263⟩
  metadata := metadata
  framed := fileFramed false
  wire := by rw [show Footer.footerLength (source false) = 175 from (fileFramed false).width.symm]; exact fileWire false
  valid := valid
  schema := schema
  leaves := by simp [metadata, schema]
  groups := [batch false, batch true]
  ordered := .cons (ordered false false rfl) (.cons (ordered true false rfl) .nil)

public theorem original :
    (∃ f : File limits .compatible, f.bytes = source false ∧ f.metadata = metadata ∧
      ∃ h : f.schema = schema, h ▸ f.groups = [batch false, batch true]) ∧
      readAll limits schema (source false) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ := by
  exact ⟨⟨writer, rfl, rfl, rfl, rfl⟩, writer.readAll_eos.1⟩

public theorem outside_strict (f : File limits) : f.bytes ≠ source false := by
  intro same
  obtain ⟨s, opened, _, _, md, _⟩ := f.read_columns
  obtain ⟨t, read, _, _, record, _⟩ := writer.read_columns
  rw [same] at opened
  cases Except.ok.inj (opened.symm.trans read)
  have first : f.metadata.schema.head? = some root := by rw [← md, record]; rfl
  cases Footer.Wire.Compatible.strict_root f.wire first rfl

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
    Page.HeaderWire.ChunkFrames limits.column.framing (source true) ⟨46, 88⟩ [frame true true] ∧
    ByteStreamSplitPage.V2Float.Sections (pageLimits limits.column).page .optional
      (source true) (frame true true) [true, true, true] (raw true) ∧
    (raw true).length = 16 :=
  ⟨framed true true, sections true true, rfl⟩

private theorem bad_page (e : Footer.SchemaElement) (physical : e.physicalType = some .int64)
    (arity : e.numChildren.getD 0 = 0) :
    decodePage limits.column .optional e (chunk true).metadata (frame true true).value
      (FlatColumn.frameBody (source true) (frame true true)) = .error (.split (.scalar .truncated)) := by
  obtain ⟨a, params, failure⟩ := wrong_extent (l := pageLimits limits.column) physical arity
    later_frame.2.1 (by decide) (by decide) (by decide) (by decide)
  change ByteStreamSplitPage.decode e .int64 a (pageLimits limits.column)
    (FlatColumn.frameBody (source true) (frame true true)) = .error (.scalar .truncated) at failure
  change FlatColumn.pageParameters .optional 0 (frame true true).value = some a at params
  simp [decodePage, chunk, params, failure, Except.mapError, bind, Except.bind]

private theorem bad_column {s : Snapshot.Checked} (b : FlatColumn.Binding s ⟨"i", .int64, .optional⟩)
    (arity : b.leaf.numChildren.getD 0 = 0) (ordinal : b.columnOrdinal = 0) (src : s.bytes = source true) (start : s.footer.start = 88)
    (at_ : s.groupAt 1 = some (rg true)) :
    FlatColumn.readColumn b limits.column policy (decodePage limits.column .optional) 1 =
      .error (.page 1 0 "i" 0 46 (.decode (.split (.scalar .truncated)))) := by
  have locate : FlatColumn.locateChunk .uncompressed limits.column policy ⟨"i", .int64, .optional⟩
      b.leaf (rg true) (chunk true).metadata 88 = .ok ⟨46, 88⟩ := by
    unfold FlatColumn.locateChunk
    rw [b.leafName]
    rfl
  have read : Page.readChunk limits.column.framing (source true) ⟨46, 88⟩ = .ok [frame true true] :=
    Page.HeaderWire.readChunk_wire later_frame.1
  have admit : FlatColumn.admitPage (ε := DecodeError) .uncompressed limits.column policy
      .optional (frame true true).value = .ok () := rfl
  have run : FlatColumn.runPage .uncompressed limits.column (decodePage limits.column .optional)
      b.leaf (chunk true).metadata (source true) (frame true true) =
        .error (.decode (.split (.scalar .truncated))) := by
    simp [FlatColumn.runPage, FlatColumn.pageChecksum, bad_page b.leaf b.leafPhysical arity, Except.mapError, bind, Except.bind]
  simp only [FlatColumn.readColumn, FlatColumn.readColumnFor, at_, ordinal, src, start,
    show ¬ limits.column.maxRows < (rg true).numRows.toNat by decide, ↓reduceIte,
    show (rg true).columns[0]? = some (chunk true) from rfl, locate, read, Except.mapError, bind, Except.bind]
  simp [admit, run, show FlatColumn.pageSlots (frame true true).value = (rg true).numRows.toNat from rfl]
  rfl

public theorem later_error :
    readAll limits schema (source true) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "i" 0 46 (.decode (.split (.scalar .truncated))))))⟩⟩ := by
  have framing := fileFramed true
  have wire := Footer.Wire.Compatible.readMetadataPrefix (fileWire true)
  rw [← show Footer.footerLength (source true) = 175 from (fileFramed true).width.symm] at wire
  obtain ⟨s, checked, src, extent, md⟩ := Snapshot.check_flat_typed (limits := limits.snapshot)
    (Failure := Error) framing wire valid
  let bs : Bindings s schema := bindingAt writer md
  have binds : bindLeaves s schema = .ok bs := bound writer md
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
      rw [extent]; exact (valid.groups (rg false) (by simp [metadata])).2.2.2 _ (by simp [rg])
    exact (column (bs i) rfl first loc rfl rfl fits (src ▸ w)).1
  have bad : group limits bs 1 (rg true) =
      .error (.column (.page 1 0 "i" 0 46 (.decode (.split (.scalar .truncated))))) := by
    have col := bad_column (bs (0 : Fin 1)) rfl rfl src (congrArg Footer.Span.start extent) second
    simp only [group, show ¬ limits.maxGroupCells < (rg true).numRows.toNat * schema.width by decide, ↓reduceIte]
    simp only [schema, WholeFile.Ordered.sequenceFin, Except.mapError, bind, Except.bind]
    erw [col]
  simp only [readAll, checked, binds, Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, count, show List.range 2 = [0,1] from rfl, Reader.denoteGroups,
    Snapshot.Checked.readGroup, first, second, good, bad,
    show (batch false).rowCount = (rg false).numRows.toNat from rfl]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt64.Fixture
