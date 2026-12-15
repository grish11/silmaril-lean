module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Thms
public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.ExampleBytes
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Footer
import all Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.File
import Silmaril.Formats.Parquet.Snapshot.Footer.Thms
import Silmaril.Semantics.Relational.Table.Thms
import Silmaril.Formats.Parquet.DeltaPage.V2Bytes.Thms
import Silmaril.Formats.Parquet.Footer.Metadata.Wire.Compatible.Thms
import Silmaril.Formats.Parquet.Page.Header.Wire.Chain.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms
import all Silmaril.Formats.Parquet.FlatColumn.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Fixture

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Examples
open Page.HeaderWire ThriftCompact.Wire

private theorem compact : HeaderV2Wire {} header (frame false).value := by
  let inner : List (Int × Value) :=
    [(1, .int .i32 3), (2, .int .i32 1), (3, .int .i32 3), (4, .int .i32 7),
     (5, .int .i32 2), (6, .int .i32 0), (7, .bool false), (8, .struct [])]
  refine ⟨[(1, .int .i32 3), (2, .int .i32 25), (3, .int .i32 25), (8, .struct inner)], ?_, ?_, ?_⟩
  · exact FieldsWire.i32 0x15 6 1 (by decide) <|
      FieldsWire.i32 0x15 50 1 (by decide) <|
      FieldsWire.i32 0x15 50 1 (by decide) <|
      FieldsWire.struct (rest := [0]) 0x5c 5 (by decide)
        (FieldsWire.i32 0x15 6 1 (by decide) <|
          FieldsWire.i32 0x15 2 1 (by decide) <|
          FieldsWire.i32 0x15 6 1 (by decide) <|
          FieldsWire.i32 0x15 14 1 (by decide) <|
          FieldsWire.i32 0x15 4 1 (by decide) <|
          FieldsWire.i32 0x15 0 1 (by decide) <|
          FieldsWire.bool 0x12 1 false (by decide) <|
          FieldsWire.struct (payload := [0]) (rest := [0]) 0x1c 1 (by decide)
            (.stop 0) (.stop 8)) (.stop 8)
  · simp [Fits, Value.Fits, FieldsFit, inner]
  · refine ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, inner, _, rfl, rfl, ?_⟩
    exact ⟨rfl, rfl, rfl, by decide, rfl, rfl, rfl, .inr rfl, by decide⟩

private theorem framed (b : Bool) (a : UInt8) :
    ChunkFrames limits.column.framing (source a) ⟨offset b, offset b + 49⟩ [frame b] := by
  refine ⟨Nat.le_add_right .., ?_, Nat.le_refl _, .cons ⟨?_, ?_, Nat.le_refl _⟩ (.nil _)⟩
  · cases b <;> simp [source, header, raw, offset]
  · cases b <;> constructor <;> decide
  · simp only [sourceSlice, source, Bytes.toList_ofList]
    cases b <;> exact compact

private theorem levels : Hybrid.Wire 1 3 [3, 5] [1, 0, 1] := by
  let run := Hybrid.Run.packed 1 [5]
  have valid : run.Valid 1 := by simp [Hybrid.Run.Valid, run, Hybrid.Run.size, Hybrid.runLimit]
  have fits : run.Fits 3 := by decide
  have values : (run.values 1).take 3 = [1, 0, 1] := by decide +kernel
  have wire : run.wire 1 = [3, 5] := by decide +kernel
  simpa only [wire, values, List.append_nil] using
    Hybrid.Wire.next (by decide : 0 < 3) valid fits (.empty : Hybrid.Wire 1 (3 - run.size) [] [])

private theorem sections (b : Bool) (a : UInt8) :
    DeltaPage.V2Bytes.Sections limits.delta.page .optional (source a) (frame b)
      ((slots b).map Option.isSome) (raw b (if b then a else 0)) := by
  refine ⟨.ofList [3, 5], .optional, false, rfl, ?_, rfl, ⟨_, levels, rfl⟩, ?_⟩
  · simp only [FlatColumn.frameBody, Footer.fileBytes, Bytes.toList, ByteArray.data_extract,
      Array.toList_extract, List.extract_eq_take_drop]
    change sourceSlice (source a) (offset b + 24) (offset b + 49) = _
    simp only [sourceSlice, source, Bytes.toList_ofList]
    cases b <;> rfl
  · change 25 < 2^31 ∧ 25 ≤ 25 ∧ 25 ≤ 25 ∧ 3 < Hybrid.runLimit ∧ 3 ≤ 3 ∧ 2 ≤ 2
    decide

private def stream (first minCode : Nat) : DeltaBinaryPacked.Stream :=
  ⟨⟨128, 4, 2, first⟩, [⟨minCode, 1, [⟨0, []⟩], [0, 0, 0]⟩]⟩

private def suffixes (b : Bool) : List Bytes := [.ofList [octet b, 97], .ofList [98]]

private theorem packed (first minCode cap : Nat) (small : first < 2^32) (minimum : minCode < 2^32) :
    (stream first minCode).Valid .int32 ⟨cap, 2, 128, 4, 1⟩ 2 := by
  refine ⟨Nat.le_refl _, ?_, ⟨by simp [stream], by simp [stream], by simp [stream], small⟩, ?_, Nat.le_refl _⟩
  · simp [DeltaBinaryPacked.Header.Valid, DeltaBinaryPacked.Header.miniblockSize, stream]
  · refine .use (by decide : 0 < 1) rfl minimum rfl ?_ .done
    rw [show (stream first minCode).header.miniblockSize = 32 by change 128 / 4 = 32; decide]
    exact .use (by decide : 0 < 1) (by decide) rfl .done

private theorem lengths : (stream 4 1).reconstruct .int32 = [2, 1] := by
  have ds : (stream 4 1).deltas = [-1] := by decide +kernel
  simp only [DeltaBinaryPacked.Stream.reconstruct, ds, List.scanl_cons, List.scanl_nil]
  decide +kernel

private theorem prefixes : (stream 0 2).reconstruct .int32 = [0, 1] := by
  have ds : (stream 0 2).deltas = [1] := by decide +kernel
  simp only [DeltaBinaryPacked.Stream.reconstruct, ds, List.scanl_cons, List.scanl_nil]
  decide +kernel

private theorem streams (b : Bool) (a : UInt8) (ok : a = 0 ∨ a = 2) :
    DeltaByteArray.Streams limits.delta.byteArray 2 (raw b a) (stream a.toNat 2) (stream 4 1) (suffixes b) := by
  have small : a.toNat < 2^32 := by rcases ok with rfl | rfl <;> decide
  refine ⟨?_, Nat.le_refl _, ?_, packed _ _ _ small (by decide), packed _ _ _ (by decide) (by decide), ?_⟩
  · cases b <;> rcases ok with rfl | rfl <;> decide +kernel
  · cases b <;> decide +kernel
  · rw [lengths]
    refine ⟨by cases b <;> decide +kernel, by cases b <;> decide +kernel, rfl, ?_⟩
    simp [suffixes, limits]

private theorem page (b : Bool) (a : UInt8) (first : (if b then a else 0) = 0) :
    DeltaPage.V2Bytes.FrameSlots limits.delta .optional (source a) (frame b) (slots b) := by
  have body := sections b a
  rw [first] at body
  refine ⟨raw b 0, body, stream 0 2, stream 4 1, suffixes b, streams b 0 (.inl rfl), ?_⟩
  rw [prefixes]
  refine .next ?_ (.next ?_ (.done _ _))
  all_goals cases b <;> constructor <;> decide +kernel

private theorem ordered (b : Bool) (a : UInt8) (first : (if b then a else 0) = 0) :
    GroupWire limits (source a) schema (rg b) (batch b) := by
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  intro i
  have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  refine ⟨chunk b, by rw [zero]; rfl, rfl, rfl, by simp [chunk], by simp [chunk], rfl, rfl,
    Int.le_refl _, Int.le_refl _, Nat.le_refl _, rfl, [frame b], [slots b], ?_,
    .cons ⟨page b a first, Nat.le_refl _⟩ .nil, rfl⟩
  cases b <;> exact framed _ a

private theorem valid : Footer.FlatTypedValid (fun _ => .byteArray) 102 32 metadata where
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
  bytes := source 0
  footer := ⟨102, 281⟩
  metadata := metadata
  framed := fileFramed 0
  wire := by rw [show Footer.footerLength (source 0) = 179 from (fileFramed 0).width.symm]; exact fileWire 0
  valid := valid
  schema := schema
  leaves := by simp [metadata, schema]
  groups := [batch false, batch true]
  ordered := .cons (ordered false 0 rfl) (.cons (ordered true 0 rfl) .nil)

public theorem original :
    (∃ f : File limits .compatible, f.bytes = source 0 ∧ f.metadata = metadata) ∧
      readAll limits schema (source 0) = .ok ⟨schema, ⟨[batch false, batch true], .eos⟩⟩ := by
  exact ⟨⟨writer, rfl, rfl⟩, writer.readAll_eos.1⟩

public theorem outside_strict (f : File limits) : f.bytes ≠ source 0 := by
  intro same
  obtain ⟨s, opened, _, _, md, _⟩ := f.read_columns
  obtain ⟨t, read, _, _, record, _⟩ := writer.read_columns
  rw [same] at opened
  cases Except.ok.inj (opened.symm.trans read)
  have first : f.metadata.schema.head? = some root := by rw [← md, record]; rfl
  cases Footer.Wire.Compatible.strict_root f.wire first rfl

public theorem short_cells :
    readAll {limits with maxGroupCells := 2} schema (source 0) =
      .ok ⟨schema, ⟨[], .readError (.decode 0 .cells)⟩⟩ := by
  obtain ⟨s, checked, _, _, md, bs, binds, _, _⟩ := writer.read_columns
  obtain ⟨count, found⟩ := Snapshot.check_groups checked
  rw [md] at count found
  have at_ : s.groupAt 0 = some (rg false) := found 0
  change s.groupCount = 2 at count
  change Snapshot.check limits.snapshot (source 0) = .ok s at checked
  change bindLeaves s schema = .ok bs at binds
  have bad : group (schema := schema) {limits with maxGroupCells := 2} bs 0 (rg false) = .error .cells := rfl
  simp only [readAll, checked, binds, Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, count, show List.range 2 = [0,1] from rfl, Reader.denoteGroups,
    Snapshot.Checked.readGroup, at_, bad]

open DeltaPage.V2Bytes (policy decodePage)

private theorem bad_page (e : Footer.SchemaElement) :
    decodePage limits.delta .optional e (chunk true).metadata (frame true).value
      (FlatColumn.frameBody (source 2) (frame true)) = .error (some (.byteArray .nonzeroFirstPrefix)) := by
  obtain ⟨a, params, tag, prep⟩ := DeltaPage.V2Bytes.prepared (sections true 2)
  have w : DeltaByteArray.Streams limits.delta.byteArray 2 (Bytes.ofList (raw true 2)).toList
      (stream 2 2) (stream 4 1) (suffixes true) := by
    rw [Bytes.toList_ofList]; exact streams true 2 (.inr rfl)
  have scalar : DeltaByteArray.decode limits.delta.byteArray 2 (.ofList (raw true 2)) =
      .error .nonzeroFirstPrefix := by
    rw [(DeltaByteArray.streams_read w).2.2, DeltaByteArray.reconstruct, ite_eq_left]
    have ds : (stream 2 2).deltas = [1] := by decide +kernel
    simp only [DeltaBinaryPacked.Stream.reconstruct, ds, List.scanl_cons, List.scanl_nil]
    decide +kernel
  have count : ((slots true).map Option.isSome).count true = 2 := by decide +kernel
  simp [decodePage, show (chunk true).metadata.codec = 0 from rfl, params, DeltaPage.decode, tag,
    DeltaPage.Encoding.ofId?, DeltaPage.Encoding.id, prep, DeltaPage.Encoding.read, count, scalar,
    Except.mapError, bind, Except.bind]

private theorem bad_column {s : Snapshot.Checked} (b : FlatColumn.Binding s ⟨"b", .byteArray, .optional⟩)
    (ordinal : b.columnOrdinal = 0) (src : s.bytes = source 2) (start : s.footer.start = 102)
    (at_ : s.groupAt 1 = some (rg true)) :
    FlatColumn.readColumn b limits.column policy (decodePage limits.delta .optional) 1 =
      .error (.page 1 0 "b" 0 53 (.decode (some (.byteArray .nonzeroFirstPrefix)))) := by
  have locate : FlatColumn.locateChunk .uncompressed limits.column policy ⟨"b", .byteArray, .optional⟩
      b.leaf (rg true) (chunk true).metadata 102 = .ok ⟨53, 102⟩ := by
    unfold FlatColumn.locateChunk
    rw [b.leafName]
    rfl
  have read : Page.readChunk limits.column.framing (source 2) ⟨53, 102⟩ = .ok [frame true] :=
    Page.HeaderWire.readChunk_wire (framed true 2)
  have admit : FlatColumn.admitPage (ε := Option DeltaPage.Error) .uncompressed limits.column policy
      .optional (frame true).value = .ok () := rfl
  have run : FlatColumn.runPage .uncompressed limits.column (decodePage limits.delta .optional)
      b.leaf (chunk true).metadata (source 2) (frame true) =
        .error (.decode (some (.byteArray .nonzeroFirstPrefix))) := by
    simp [FlatColumn.runPage, FlatColumn.pageChecksum, bad_page, Except.mapError, bind, Except.bind]
  simp only [FlatColumn.readColumn, FlatColumn.readColumnFor, at_, ordinal, src, start,
    show ¬ limits.column.maxRows < (rg true).numRows.toNat by decide, ↓reduceIte,
    show (rg true).columns[0]? = some (chunk true) from rfl, locate, read, Except.mapError, bind, Except.bind]
  simp [admit, run, show FlatColumn.pageSlots (frame true).value = (rg true).numRows.toNat from rfl]
  rfl

public theorem later_error :
    readAll limits schema (source 2) = .ok ⟨schema, ⟨[batch false],
      .readError (.decode 1 (.column (.page 1 0 "b" 0 53 (.decode (some (.byteArray .nonzeroFirstPrefix))))))⟩⟩ := by
  have framing := fileFramed 2
  have wire := Footer.Wire.Compatible.readMetadataPrefix (fileWire 2)
  rw [← show Footer.footerLength (source 2) = 179 from (fileFramed 2).width.symm] at wire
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
    obtain ⟨rows, cells, cols⟩ := ordered false 2 rfl
    apply assemble bs 0 _ _ rows cells
    intro i
    obtain ⟨c, loc, w⟩ := cols i
    have zero : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    have eq : c = chunk false := by rw [zero] at loc; exact Option.some.inj loc.symm
    subst c
    have fits : Footer.ColumnBounds s.footer.start (chunk false) := by
      rw [extent]; exact (valid.groups (rg false) (by simp [metadata])).2.2.2 _ (by simp [rg])
    exact (DeltaPage.V2Bytes.column (bs i) first loc rfl rfl fits (src ▸ w)).1
  have bad : group limits bs 1 (rg true) =
      .error (.column (.page 1 0 "b" 0 53 (.decode (some (.byteArray .nonzeroFirstPrefix))))) := by
    have col := bad_column (bs (0 : Fin 1)) rfl src (congrArg Footer.Span.start extent) second
    simp only [group, show ¬ limits.maxGroupCells < (rg true).numRows.toNat * schema.width by decide, ↓reduceIte]
    simp only [schema, WholeFile.Ordered.sequenceFin, Except.mapError, bind, Except.bind]
    erw [col]
  simp only [readAll, checked, binds, Snapshot.Checked.readAll, Reader.readAll_opened]
  simp [Snapshot.Checked.source, count, show List.range 2 = [0,1] from rfl, Reader.denoteGroups,
    Snapshot.Checked.readGroup, first, second, good, bad,
    show (batch false).rowCount = (rg false).numRows.toNat from rfl]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Fixture
