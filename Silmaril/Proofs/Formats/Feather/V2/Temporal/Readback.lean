module

public import Silmaril.Formats.Feather.V2.Temporal.Defs
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
-- Unfold the descriptor splitter only to reconstruct structural assignments.
import all Silmaril.Formats.Arrow.MixedFlat.Defs
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal

theorem bind_fields {source : List SchemaReader.Field} {fields : List MixedFlat.Timestamp.Field}
    (wire : List.Forall₂ FieldWire source fields) (start : Nat) :
    (source.zipIdx start).mapM (fun (f, i) => MixedFlat.Timestamp.bindField f i) = .ok fields := by
  induction wire generalizing start with
  | nil => rfl
  | cons h _ ih =>
    rw [List.zipIdx_cons, List.mapM_cons, ih]
    cases h with
    | int32 | utf8 => rfl
    | timestamp zone => rcases zone with rfl | rfl <;> rfl

private theorem place {b : TimestampBatch.Binding} {bitmap : KBytes}
    {entries : List (TimestampBatch.Value b × Nat)} {slots : TimestampBatch.Column b}
    (bits : List.Forall₂ (TimestampBatch.SlotWire bitmap) entries slots) :
    entries.mapM (TimestampBatch.place bitmap) = .ok slots := by
  induction bits with
  | nil => rfl
  | cons bit _ ih =>
    obtain ⟨valid, hv, rfl⟩ := bit
    rw [List.mapM_cons, ih, TimestampBatch.place, hv]
    rfl

theorem read_ticks {limits : Limits} {body : KBytes} {b : TimestampBatch.Binding}
    {node : FieldNode} {bitmap data : Buffer} {counts : List (Option Int)}
    (w : TickWire body b node bitmap data counts)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ limits.bodyBytes)
    (fields : 0 < limits.fields) (rows : node.length ≤ limits.rows)
    (nulls : node.nullCount ≤ node.length ∧ (b.nullable = false → node.nullCount = 0))
    (ordered : BuffersFit body.len 0 [bitmap, data]) :
    TimestampBatch.decodeBatch limits b
      (TimestampStream.Ordered.columnMessage node.length body.len node bitmap data) body =
        .ok w.slots := by
  have view : TimestampBatch.batchView limits b
      (TimestampStream.Ordered.columnMessage node.length body.len node bitmap data) body =
      .ok ⟨node, Body.sliceBuffer body bitmap, Parquet.Plain.encodeInt64 w.words⟩ := by
    simp [TimestampBatch.batchView, TimestampStream.Ordered.columnMessage, wf, align,
      Nat.not_lt.mpr size, Nat.ne_of_gt fields, Nat.not_lt.mpr rows, ordered, nulls.1,
      w.validity, w.extent, w.payload]
    exact nulls.2
  have decoded : b.metadata.decodeBufferLE node.length (Parquet.Plain.encodeInt64 w.words) =
      .ok (w.words.map b.metadata.decode) := by
    unfold ColumnarTimestamp.Arrow.Metadata.decodeBufferLE ColumnarTimestamp.Wire.decodeLE
    rw [← w.length, Parquet.Plain.decodeInt64_encodeInt64]
    rfl
  simp [TimestampBatch.decodeBatch, view, decoded, place w.bits, w.nulls,
    Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

private theorem slots {α : Type} (inject : α → Value) (extract : Value → Option α)
    (inverse : ∀ a, extract (inject a) = some a) (xs : List (Option α)) :
    (xs.map (Option.map inject)).mapM (MixedFlat.Timestamp.primitiveSlot extract) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons, ih]
    cases x with
    | none => rfl
    | some a => simp [MixedFlat.Timestamp.primitiveSlot, inverse, Bind.bind, Except.bind,
        Pure.pure, Except.pure]

private theorem read_column {limits : Limits} {body : KBytes} {field : MixedFlat.Timestamp.Field}
    {rows : Nat} {group : MixedFlat.Group rows} {column : MixedFlat.Timestamp.Column}
    (w : ColumnWire body field group column) (layout : group.field = field.layout)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ limits.bodyBytes)
    (fields : 0 < limits.fields) (bound : rows ≤ limits.rows) :
    MixedFlat.Timestamp.readColumn limits body field group = .ok column := by
  rcases field with ⟨name, nullable, kind⟩
  cases kind <;> cases column <;> try contradiction
  case int32.int32 xs =>
    obtain ⟨buffers, next, wire⟩ := w
    simp only [MixedFlat.Timestamp.readColumn, MixedFlat.Timestamp.Field.layout, next,
      (Body.readColumn_iff ..).mpr wire, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [slots]
    exact fun _ => rfl
  case utf8.utf8 xs =>
    obtain ⟨buffers, next, wire⟩ := w
    simp only [MixedFlat.Timestamp.readColumn, MixedFlat.Timestamp.Field.layout, next,
      (Body.readColumn_iff ..).mpr wire, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [slots]
    exact fun _ => rfl
  case timestamp.timestamp m xs =>
    obtain ⟨bitmap, data, pair, fit, ⟨ticks⟩⟩ := w
    have nulls := group.nullsFit
    rw [layout] at nulls
    have decoded := read_ticks ticks wf align size fields (group.rowsExact.le.trans bound)
      ⟨nulls.1.trans group.rowsExact.ge, nulls.2⟩ fit
    rw [group.rowsExact] at decoded
    simp [MixedFlat.Timestamp.readColumn, pair, decoded, ← ticks.observed,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem read_columns {limits : Limits} {body : KBytes} {rows : Nat}
    {fields : List MixedFlat.Timestamp.Field} {groups : List (MixedFlat.Group rows)}
    {columns : List MixedFlat.Timestamp.Column} (w : ColumnsWire body fields groups columns)
    (layout : groups.map MixedFlat.Group.field = fields.map MixedFlat.Timestamp.Field.layout)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ limits.bodyBytes)
    (width : fields.length ≤ limits.fields) (bound : rows ≤ limits.rows) (i : Nat) :
    MixedFlat.Timestamp.readColumns limits body i fields groups = .ok columns := by
  induction w generalizing i with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := List.cons.inj layout
    simp only [List.length_cons] at width
    rw [MixedFlat.Timestamp.readColumns, read_column head first wf align size (by omega) bound,
      ih rest (by omega)]
    rfl

section
open MixedFlat

private theorem assign_groups {rows : Nat} (gs : List (Group rows)) (i : Nat)
    (primitive : ∀ g ∈ gs, g.field.kind.isView = false) :
    ∃ a, assign rows (gs.map Group.field) (gs.map Group.node) [] (gs.flatMap Group.buffers) i =
      .ok a ∧ a.groups = gs := by
  induction gs generalizing i with
  | nil => exact ⟨_, rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨a, ha, he⟩ := ih (i + 1) (by intro t ht; exact primitive t (by simp [ht]))
    have pv := primitive g (by simp)
    rcases g with ⟨⟨name, nullable, kind⟩, node, count, buffers, size, nulls, ck, width⟩
    cases kind with
    | view _ => contradiction
    | primitive k =>
      cases count with
      | some _ => contradiction
      | none =>
        simp only [Option.getD_none, Nat.add_zero] at width
        have valid := And.intro size nulls
        change ∃ a, assign rows (⟨name, nullable, .primitive k⟩ :: gs.map Group.field)
          (node :: gs.map Group.node) [] (buffers ++ gs.flatMap Group.buffers) i = .ok a ∧ _
        simp only [assign, dite_eq_left valid, Kind.isView, splitCount, Option.getD_none,
          Nat.add_zero, ← width, List.take_left, dite_true]
        have tail : ∃ rest, assign rows (gs.map Group.field) (gs.map Group.node) []
            ((buffers ++ gs.flatMap Group.buffers).drop (Kind.primitive k).baseBuffers)
            (i + 1) = .ok rest ∧ rest.groups = gs := by
          rw [← width, List.drop_left]
          exact ⟨a, ha, he⟩
        obtain ⟨rest, hr, eq⟩ := tail
        rw [hr]
        exact ⟨_, rfl, congrArg (_ :: ·) eq⟩

private theorem assign_exact {rows : Nat} {fs : List MixedFlat.Timestamp.Field}
    {nodes : List FieldNode} {buffers : List Buffer}
    (a : Assignment rows (fs.map MixedFlat.Timestamp.Field.layout) nodes [] buffers) :
    assign rows (fs.map MixedFlat.Timestamp.Field.layout) nodes [] buffers 0 = .ok a := by
  have primitive : ∀ g ∈ a.groups, g.field.kind.isView = false := by
    intro g hg
    have mem : g.field ∈ fs.map MixedFlat.Timestamp.Field.layout :=
      a.fieldsExact ▸ List.mem_map_of_mem hg
    obtain ⟨f, _, eq⟩ := List.mem_map.mp mem
    rw [← eq]
    rfl
  have h := assign_groups a.groups 0 primitive
  rw [a.fieldsExact, a.nodesExact, a.buffersExact] at h
  obtain ⟨rest, hr, eq⟩ := h
  cases rest; cases a; cases eq
  exact hr

end

private theorem budget {limits : ObservationLimits} {fields rows : Nat}
    (r : rows ≤ limits.totalRows) (c : fields * rows ≤ limits.totalCells) :
    Body.checkBudget limits fields rows = .ok () := by
  simp [Body.checkBudget, Nat.not_lt.mpr r, Nat.not_lt.mpr c]

private theorem read_parsed {limits : ObservationLimits} {body : KBytes} {record : RecordBatch}
    {fields : List MixedFlat.Timestamp.Field} {columns : List MixedFlat.Timestamp.Column}
    (a : MixedFlat.Assignment record.rowCount (fields.map MixedFlat.Timestamp.Field.layout)
      record.nodes [] record.buffers)
    (wire : ColumnsWire body fields a.groups columns)
    (wf : body.wf = true) (align : body.len % 8 = 0) (size : body.len ≤ limits.ipc.bodyBytes)
    (ordered : BuffersFit body.len 0 record.buffers)
    (width : fields.length ≤ limits.ipc.fields) (bound : record.rowCount ≤ limits.ipc.rows)
    (r : record.rowCount ≤ limits.totalRows) (c : fields.length * record.rowCount ≤ limits.totalCells) :
    MixedFlat.Timestamp.readParsed limits fields record body.len body =
      .ok ⟨record.rowCount, columns⟩ := by
  have plan : MixedFlat.bindBatch {observation := limits} (fields.map MixedFlat.Timestamp.Field.layout)
      (MixedFlat.Timestamp.recordMetadata record body.len) body =
      .ok ⟨a, wf, rfl, ordered⟩ := by
    simp [MixedFlat.bindBatch, MixedFlat.Timestamp.recordMetadata, wf, align,
      Nat.not_lt.mpr size, Nat.not_lt.mpr width, Nat.not_lt.mpr bound, budget r c,
      assign_exact a, ordered, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [MixedFlat.Timestamp.readParsed, plan,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  erw [read_columns wire a.fieldsExact wf align size width bound 0]

theorem read_record {limits : ObservationLimits} {input : KBytes} {fields : List MixedFlat.Timestamp.Field}
    {block : FileBlock} {batch : MixedFlat.Timestamp.Batch} {prior : Nat}
    (w : RecordWire limits.ipc input fields block batch)
    (wf : input.wf = true) (prefixSize : 8 ≤ block.metadataLength)
    (aligned : (block.offset + block.metadataLength) % 8 = 0) (padded : block.bodyLength % 8 = 0)
    (inside : block.endOffset ≤ input.len) (width : fields.length ≤ limits.ipc.fields)
    (rows : prior + batch.rowCount ≤ limits.totalRows)
    (cells : fields.length * (prior + batch.rowCount) ≤ limits.totalCells) :
    readEnvelope limits.ipc input block.offset = .ok (.metadata (block.metadataLength - 8)) ∧
      MixedFlat.Timestamp.readRecord limits input fields prior block.offset (block.metadataLength - 8) =
        .ok (batch, block.endOffset) := by
  refine ⟨(readEnvelope_iff _ _ _ _ wf).mpr w.envelope, ?_⟩
  let body := input.slice (block.offset + block.metadataLength) block.bodyLength
  have read : readBody limits.ipc input (block.offset + block.metadataLength) block.bodyLength =
      .ok body := (readBody_iff ..).mpr ⟨aligned, padded, w.bodyLimit, inside, rfl⟩
  have len := (body_exact wf read).1
  rw [w.rows] at rows cells
  have parsed : MixedFlat.Timestamp.readParsed limits fields w.record block.bodyLength body = .ok batch := by
    rw [← len]
    have shape : batch = ⟨w.record.rowCount, batch.columns⟩ := by rw [← w.rows]
    conv_rhs => rw [shape]
    apply read_parsed w.assignment w.columns (KBytes.wf_slice _ _ _ wf inside)
      (len.symm ▸ padded) (len.symm ▸ w.bodyLimit) (len.symm ▸ w.ordered) width w.rowLimit (by omega)
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans cells
  have start : block.offset + 8 + (block.metadataLength - 8) = block.offset + block.metadataLength :=
    by omega
  simp [MixedFlat.Timestamp.readRecord, w.message, start, read, budget rows cells, parsed,
    FileBlock.endOffset, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem read_records {limits : ObservationLimits} {input : KBytes}
    {fields : List MixedFlat.Timestamp.Field} {blocks : List FileBlock}
    {batches : List MixedFlat.Timestamp.Batch} {footerStart prior cursor : Nat}
    (records : List.Forall₂ (fun b t => Nonempty (RecordWire limits.ipc input fields b t)) blocks batches)
    (wf : input.wf = true) (width : fields.length ≤ limits.ipc.fields)
    (fits : FileReader.BlocksFit footerStart cursor blocks) (inside : footerStart ≤ input.len)
    (eos : readEnvelope limits.ipc input (footerStart - 8) = .ok .eos)
    (rows : prior + (batches.map MixedFlat.Timestamp.Batch.rowCount).sum ≤ limits.totalRows)
    (cells : fields.length * (prior + (batches.map MixedFlat.Timestamp.Batch.rowCount).sum) ≤
      limits.totalCells) :
    Reads limits input fields footerStart prior cursor blocks batches := by
  induction records generalizing cursor prior with
  | nil =>
    change cursor + 8 = footerStart at fits
    exact .eos fits (by rwa [show footerStart - 8 = cursor by omega] at eos)
  | @cons block batch blocks batches head tail ih =>
    obtain ⟨offset, alignment, size, padded, aligned, before, rest⟩ := fits
    subst cursor
    obtain ⟨w⟩ := head
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc] at rows cells
    have bound := (Nat.mul_le_mul_left fields.length (Nat.le_add_right ..)).trans cells
    obtain ⟨prefixRead, read⟩ := read_record w wf size (by omega) aligned (before.trans inside)
      width (by omega) bound
    exact .record rfl prefixRead read (ih rest rows cells)

private theorem schema_before {start cursor : Nat} {blocks : List FileBlock}
    (fits : FileReader.BlocksFit start cursor blocks) : cursor + 8 ≤ start := by
  cases blocks with
  | nil => exact fits.le
  | cons block _ =>
    obtain ⟨offset, _, length, _, _, inside, _⟩ := fits
    unfold FileBlock.endOffset at inside
    omega

theorem read_file {limits : ObservationLimits} {input : KBytes} {table : MixedFlat.Timestamp.Stream}
    (w : WholeWire limits input table) :
    FileReader.readFooterSpan limits.ipc input = .ok w.span ∧
    readEnvelope limits.ipc input 8 = .ok (.metadata w.schemaSize) ∧
    (w.footer.schema.fields.zipIdx.mapM fun (f, i) => MixedFlat.Timestamp.bindField f i) =
      .ok table.fields ∧
    w.footer.blocks.length = table.batches.length ∧
    Reads limits input table.fields w.span.start 0 (16 + w.schemaSize) w.footer.blocks table.batches := by
  have before := schema_before w.blocks
  have extent := w.span.extent
  have start : input.len - 10 - w.span.length = w.span.start := by omega
  refine ⟨?_, (readEnvelope_iff _ _ _ _ w.span.source).mpr w.schemaPrefix, bind_fields w.fields 0,
    w.records.length_eq, ?_⟩
  · have positive := w.span.positive
    simp (disch := omega) [FileReader.readFooterSpan, w.span.source, w.leading, w.padding, w.trailing,
      w.lengthWord, Nat.not_le.mpr w.signedLength, Nat.not_lt.mpr w.footerLimit,
      start, w.span.aligned, ite_eq_right, dite_eq_right]
  · apply read_records w.records w.span.source w.fieldLimit w.blocks (by omega)
      ((readEnvelope_iff _ _ _ _ w.span.source).mpr w.eos)
    · simpa using w.rowLimit
    · simpa using w.cellLimit

private theorem reads_unique {limits : ObservationLimits} {input : KBytes}
    {fields : List MixedFlat.Timestamp.Field} {footerStart rows cursor : Nat}
    {blocks : List FileBlock} {xs ys : List MixedFlat.Timestamp.Batch}
    (x : Reads limits input fields footerStart rows cursor blocks xs)
    (y : Reads limits input fields footerStart rows cursor blocks ys) : xs = ys := by
  induction x generalizing ys with
  | eos => cases y; rfl
  | record _ _ a _ ih =>
    cases y with
    | record _ _ b tail =>
      have same := (Prod.mk.inj (Except.ok.inj (a.symm.trans b))).1
      cases same
      rw [ih tail]

theorem unique {limits : ObservationLimits} {input : KBytes} {x y : MixedFlat.Timestamp.Stream}
    (left : Rel limits input x) (right : Rel limits input y) : x = y := by
  obtain ⟨a⟩ := left
  obtain ⟨b⟩ := right
  obtain ⟨sa, pa, fa, _, ra⟩ := read_file a
  obtain ⟨sb, pb, fb, _, rb⟩ := read_file b
  have span := Except.ok.inj (sa.symm.trans sb)
  have size := Envelope.metadata.inj (Except.ok.inj (pa.symm.trans pb))
  have footer := a.footerMetadata
  rw [span] at footer
  have index := Except.ok.inj (footer.symm.trans b.footerMetadata)
  rw [index] at fa
  have fields := Except.ok.inj (fa.symm.trans fb)
  rw [span, size, index, fields] at ra
  have batches := reads_unique ra rb
  cases x; cases y; cases fields; cases batches
  rfl

private theorem cells_length {buffers : Body.ColumnBuffers} {indices : List Nat} {xs : Column}
    (w : Body.CellsWire buffers indices xs) : xs.length = indices.length := by
  induction indices generalizing xs with
  | nil => cases xs <;> simp_all [Body.CellsWire]
  | cons i is ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => exact congrArg Nat.succ (ih w.2)

private theorem columns_shape {body : KBytes} {rows : Nat} {fields : List MixedFlat.Timestamp.Field}
    {groups : List (MixedFlat.Group rows)} {columns : List MixedFlat.Timestamp.Column}
    (w : ColumnsWire body fields groups columns) :
    List.Forall₂ (ColumnShape rows) fields columns := by
  induction w with
  | nil => exact .nil
  | @cons field _ group _ column _ head _ ih =>
    refine .cons ?_ ih
    rcases field with ⟨name, nullable, kind⟩
    cases kind <;> cases column <;> try contradiction
    case timestamp.timestamp =>
      obtain ⟨_, _, _, _, ⟨ticks⟩⟩ := head
      simpa [ColumnShape, ticks.observed, TimestampBatch.Writer.tickCounts, ticks.length,
        group.rowsExact] using ticks.bits.length_eq.symm
    all_goals
      obtain ⟨_, _, wire⟩ := head
      simpa [ColumnShape, group.rowsExact] using cells_length wire.2.2.1

theorem shape {limits : ObservationLimits} {input : KBytes} {table : MixedFlat.Timestamp.Stream}
    (rel : Rel limits input table) {batch : MixedFlat.Timestamp.Batch} (mem : batch ∈ table.batches) :
    List.Forall₂ (ColumnShape batch.rowCount) table.fields batch.columns := by
  obtain ⟨w⟩ := rel
  have records := w.records
  generalize w.footer.blocks = blocks, table.batches = batches at records mem
  induction records with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · obtain ⟨wire⟩ := head
      rw [wire.rows]
      exact columns_shape wire.columns
    · exact ih rest

private theorem trailing {limits : ObservationLimits} {input : KBytes}
    {fields : List MixedFlat.Timestamp.Field} {start rows cursor : Nat}
    {blocks : List FileBlock} {batches : List MixedFlat.Timestamp.Batch}
    (h : Reads limits input fields start rows cursor blocks batches) (more : start < input.len)
    (index fuel : Nat) (enough : blocks.length ≤ fuel) :
    MixedFlat.Timestamp.readBatches limits input fields fuel index rows cursor =
      .error (.batch (index + blocks.length) .trailingBytes) := by
  induction h generalizing index fuel with
  | eos last env =>
    simp [MixedFlat.Timestamp.readBatches, env, last, Nat.ne_of_lt more,
      Except.mapError, Bind.bind, Except.bind]
  | record _ env read _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ k =>
      have tail := ih (index + 1) k (by simpa using enough)
      simp [MixedFlat.Timestamp.readBatches, env, read, tail, Nat.add_assoc, Nat.add_comm 1,
        Except.mapError, Bind.bind, Except.bind]

theorem stream_rejects_footer {limits : ObservationLimits} {input : KBytes}
    {table : MixedFlat.Timestamp.Stream} (w : WholeWire limits input table) :
    MixedFlat.Timestamp.readBatches limits input table.fields limits.ipc.batches 0 0 (16 + w.schemaSize) =
      .error (.batch table.batches.length .trailingBytes) := by
  have extent := w.span.extent
  have h := trailing (read_file w).2.2.2.2 (by omega) 0 limits.ipc.batches w.batchLimit
  simpa [w.records.length_eq] using h

end Silmaril.Proofs.Formats.Feather.V2.Temporal
