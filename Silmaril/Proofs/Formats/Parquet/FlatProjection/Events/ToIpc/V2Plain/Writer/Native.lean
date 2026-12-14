module

public import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Int32Schema.Thms
import Silmaril.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Record.Thms
import Silmaril.Formats.Parquet.FlatColumn.Expanded.Chunk.Bytes.Ordered.Nullable.Thms
import Silmaril.Formats.Arrow.Writer.Packed.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Prelude.Bytes.Thms
import Mathlib.Data.List.FinRange
import all Silmaril.Formats.Arrow.MixedFlat.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native

open Silmaril.Formats Silmaril.Formats.Parquet
open FlatProjection.Events FlatProjection.Events.ToIpc
open Arrow Arrow.MixedFlat
open Arrow.Writer (NamedColumn ColumnValues)

private theorem slots_exact (slots : List (Option Int32)) :
    (slots.map (Option.map Arrow.Value.int32)).mapM
      (Timestamp.primitiveSlot fun | .int32 v => some v | _ => none) = .ok slots := by
  induction slots with
  | nil => rfl
  | cons v vs ih => rw [List.map_cons, List.mapM_cons, ih]; cases v <;> rfl

private def native (c : NamedColumn) : Timestamp.Field := ⟨c.name, c.nullable, .int32⟩

/-- The primitive column relation consumes two descriptors per INT32. Match
that split to the mixed reader's assignment at the same position. -/
private theorem assign_read {α : Type} (xs : List α) (col : α → NamedColumn) (slots : α → List (Option Int32))
    (limits : Arrow.Limits) (body : KBytes) (rows index : Nat) (descs : List Arrow.Buffer)
    (int32 : ∀ x, (col x).values = .int32 (slots x))
    (valid : ∀ x, (col x).node.length = rows ∧ (col x).node.nullCount ≤ rows ∧
      ((col x).nullable = false → (col x).node.nullCount = 0))
    (wire : Arrow.Body.ColumnsWire body (xs.map fun x => (col x).field) (xs.map fun x => (col x).node)
      descs (xs.map fun x => (col x).values.observe)) :
    ∃ a, MixedFlat.assign rows (xs.map fun x => (native (col x)).layout) (xs.map fun x => (col x).node)
        [] descs index = .ok a ∧
      Timestamp.readColumns limits body index (xs.map fun x => native (col x)) a.groups =
        .ok (xs.map fun x => .int32 (slots x)) := by
  induction xs generalizing index descs with
  | nil =>
    cases descs with
    | nil => exact ⟨_, rfl, rfl⟩
    | cons _ _ => contradiction
  | cons x xs ih =>
    obtain ⟨buf, rest, next, head, tail⟩ := wire
    simp only [NamedColumn.field, int32, ColumnValues.type, Arrow.Body.nextColumn] at next
    cases descs with
    | nil => contradiction
    | cons b ds =>
      cases ds with
      | nil => contradiction
      | cons v ds =>
        cases next
        obtain ⟨a, assigned, read⟩ := ih (index + 1) rest tail
        have ok := valid x
        let g : MixedFlat.Group rows :=
          ⟨(native (col x)).layout, (col x).node, none, [b, v], ok.1, ok.2, rfl, rfl⟩
        have first : Timestamp.readColumn limits body (native (col x)) g = .ok (.int32 (slots x)) := by
          have cells := (Arrow.Body.readColumn_iff _ _ _).mpr head
          simp only [int32 x, ColumnValues.observe] at cells
          simp only [Timestamp.readColumn, g, native, Timestamp.Field.layout, Arrow.Body.nextColumn,
            Arrow.Body.nextColumnUsing, cells, bind, Except.bind, pure, Except.pure]
          erw [slots_exact]
        change ∃ a', MixedFlat.assign rows ((native (col x)).layout :: xs.map fun y => (native (col y)).layout)
          ((col x).node :: xs.map fun y => (col y).node) [] (b :: v :: rest) index = .ok a' ∧
          Timestamp.readColumns limits body index (native (col x) :: xs.map fun y => native (col y)) a'.groups =
            .ok (.int32 (slots x) :: xs.map fun y => .int32 (slots y))
        rw [MixedFlat.assign, dite_eq_left (show (col x).node.length = rows ∧ _ ∧
          ((native (col x)).layout.nullable = false → _) from ok)]
        simp [MixedFlat.splitCount, native, Timestamp.Field.layout, MixedFlat.Kind.isView,
          MixedFlat.Kind.baseBuffers, bind, Except.bind, pure, Except.pure]
        erw [assigned]
        refine ⟨_, rfl, ?_⟩
        change Timestamp.readColumns limits body index (native (col x) :: xs.map fun y => native (col y)) (g :: a.groups) = _
        rw [Timestamp.readColumns, first, read]
        rfl

variable {checked : Checked} {framing : Page.Limits} (p : Int32Projection checked framing)
  (j : Fin checked.snapshot.metadata.rowGroups.length) {output : Arrow.ObservationLimits}

private def named (i : Fin checked.width) : NamedColumn :=
  ⟨p.name i, (p.layout i).repetition == .optional, .int32 (p.slots i j)⟩

private theorem node_valid (i : Fin checked.width) :
    (named p j i).node.length = (p.ipcBatch j).rowCount ∧
    (named p j i).node.nullCount ≤ (p.ipcBatch j).rowCount ∧
    ((named p j i).nullable = false → (named p j i).node.nullCount = 0) := by
  refine ⟨p.length_slots i j, List.countP_le_length.trans_eq (p.length_slots i j), ?_⟩
  cases h : p.layout i with
  | optional => simp [named, h, FlatColumn.Layout.repetition]
  | required =>
    obtain ⟨_, _, _, col⟩ := p.witness i j
    obtain ⟨vs, eq⟩ := col.facts.2.2.2 h
    simp [named, NamedColumn.node, ColumnValues.nullCount, eq]

private theorem budget (caps : p.PrefixFits output) (rows : Nat) (le : rows ≤ p.batch.rowCount) :
    Arrow.Body.checkBudget output p.ipcStream.fields.length rows = .ok () := by
  simp [Arrow.Body.checkBudget, Int32Projection.ipcStream, fields, Int32Projection.schema,
    Nat.not_lt.mpr (le.trans caps.rows), Nat.not_lt.mpr ((Nat.mul_le_mul_left _ le).trans caps.cells)]

theorem readParsed_int32_record (caps : p.PrefixFits output) (fits : p.RecordFits j output)
    {body : KBytes} (wf : body.wf = true) (bytes : body.toList = (p.recordBuffers j).2.toList) :
    Timestamp.readParsed output p.ipcStream.fields
      ⟨(p.ipcBatch j).rowCount, (p.recordColumns j).map Prod.fst, (p.recordBuffers j).1⟩
      (p.recordBuffers j).2.len body = .ok (p.ipcBatch j) := by
  obtain ⟨_, size, orig, align, packed⟩ := packed_int32_record p j
  have extent : (p.recordBuffers j).2.len = body.len := by
    rw [← KBytes.length_toList _ wf, bytes, KBytes.length_toList _ orig]
  have ordered : Arrow.BuffersFit body.len 0 (p.recordBuffers j).1 := by
    rw [← extent]
    exact Arrow.Writer.packBuffers_fits _
  let xs := List.finRange checked.width
  let col := named p j
  have parts : (xs.map col).flatMap (fun c => c.values.emit) = (p.recordColumns j).flatMap Prod.snd := by
    simp [xs, col, named, Int32Projection.recordColumns, List.ofFn_eq_map, List.flatMap_map]
  have small : ∀ c ∈ xs.map col, c.values.OffsetFits := by
    intro c mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    trivial
  rw [← bytes, ← parts] at packed
  have wire := Arrow.Writer.packedColumns wf ordered small packed
  simp only [List.map_map, Function.comp_def] at wire
  have split := assign_read xs col (fun i => p.slots i j) output.ipc body (p.ipcBatch j).rowCount
    0 _ (fun _ => rfl) (node_valid p j) wire
  have names : xs.map (fun i => native (col i)) = p.ipcStream.fields := by
    simp [Int32Projection.ipcStream, fields, Int32Projection.schema, List.ofFn_eq_map, native, col, named, xs, field]
  have layouts : xs.map (fun i => (native (col i)).layout) = p.ipcStream.fields.map Timestamp.Field.layout := by
    rw [← names, List.map_map]; rfl
  have nodes : xs.map (fun i => (col i).node) = (p.recordColumns j).map Prod.fst := by
    simp [xs, col, named, NamedColumn.node, ColumnValues.length, ColumnValues.nullCount, Int32Projection.recordColumns,
      List.ofFn_eq_map, Function.comp_def, p.length_slots, Int32Projection.ipcBatch]
  rw [layouts, nodes, names] at split
  obtain ⟨a, assigned, read⟩ := split
  have cols : (xs.map fun i => Timestamp.Column.int32 (p.slots i j)) = (p.ipcBatch j).columns :=
    List.ofFn_eq_map.symm
  rw [cols] at read
  have width : p.ipcStream.fields.length = checked.width := by
    simp [Int32Projection.ipcStream, fields, Int32Projection.schema]
  have total : (p.ipcBatch j).rowCount ≤ p.batch.rowCount := by
    change _ ≤ (List.ofFn fun k => (p.ipcBatch k).rowCount).sum
    have mem : (p.ipcBatch j).rowCount ∈ (List.ofFn fun k => (p.ipcBatch k).rowCount) := List.mem_ofFn.mpr ⟨j, rfl⟩
    obtain ⟨a, b, eq⟩ := List.append_of_mem mem
    rw [eq, List.sum_append, List.sum_cons]
    omega
  simp [Timestamp.readParsed, Timestamp.recordMetadata, MixedFlat.bindBatch, wf, extent,
    show body.len % 8 = 0 from extent ▸ align, Nat.not_lt.mpr (extent.symm.trans_le (size.trans_le fits.body)),
    Nat.not_lt.mpr (width.trans_le caps.fields), Nat.not_lt.mpr fits.rows, budget p caps _ total,
    assigned, ordered, read, bind, Except.bind, Except.mapError, pure, Except.pure]

open Arrow.StreamWriter (Window eos)

theorem readRecord_int32_at (caps : p.PrefixFits output) (fits : p.RecordFits j output)
    {whole : KBytes} {start rows : Nat} (w : Window (p.recordFrame j) whole start)
    (aligned : start % 8 = 0) (total : rows + (p.ipcBatch j).rowCount ≤ p.batch.rowCount) :
    let size := Arrow.MetadataWriter.wireSize (p.recordMessage j)
    Arrow.readEnvelope output.ipc whole start = .ok (.metadata size) ∧
      Timestamp.readRecord output whole p.ipcStream.fields rows start size =
        .ok (p.ipcBatch j, start + (p.recordFrame j).len) := by
  obtain ⟨body, raw⟩ := record_int32_admitted p j caps fits
  have encoded := Arrow.MetadataWriter.emit_of_serialize_of_readback raw (readMessage_int32_record p j caps fits)
  have framed : Arrow.StreamWriter.emitFrame output.ipc (p.recordMessage j) (p.recordBuffers j).2 =
      .ok (p.recordFrame j) := Arrow.StreamWriter.emitFrame_of_metadata body encoded
  obtain ⟨wf, len, env, msg, extracted, read, bytes⟩ := Arrow.StreamWriter.emitFrame_exact framed
  refine ⟨w.readEnvelope_at aligned wf env, ?_⟩
  obtain ⟨_, _, _, bound, slice⟩ := (Arrow.readBody_iff _ _ _ _ _).mp read
  have parsed := readParsed_int32_record p j caps fits (slice.symm ▸ KBytes.wf_slice _ _ _ wf bound) bytes
  have inside := w.readBody_at aligned read
  rw [Timestamp.readRecord, w.slice 8 _ (by omega), msg]
  simp only [Int32Projection.recordMessage, Except.mapError, bind, Except.bind] at inside len ⊢
  rw [Nat.add_assoc start 8, inside]
  simp only [budget p caps _ total, parsed, pure, Except.pure, len, Nat.add_assoc]

private theorem subwindow {a b c : KBytes} {i k : Nat} (outer : Window b c i) (inner : Window a b k) :
    Window a c (i + k) := by
  induction outer with
  | self => simpa using inner
  | left _ back ih => exact .left ih back
  | right front _ ih => simpa only [Nat.add_assoc] using Window.right front ih

private theorem records (caps : p.PrefixFits output) (fits : ∀ k, p.RecordFits k output)
    (js : List (Fin checked.snapshot.metadata.rowGroups.length)) (whole : KBytes)
    (fuel index rows start : Nat) (room : js.length ≤ fuel)
    (total : rows + (js.map fun k => (p.ipcBatch k).rowCount).sum ≤ p.batch.rowCount)
    (aligned : start % 8 = 0)
    (w : Window ((js.map p.recordFrame).foldr (· ++ ·) eos) whole start)
    (stop : start + ((js.map p.recordFrame).foldr (· ++ ·) eos).len = whole.len) :
    ((js.map p.recordFrame).foldr (· ++ ·) eos).wf = true ∧
      Timestamp.readBatches output whole p.ipcStream.fields fuel index rows start = .ok (js.map p.ipcBatch) := by
  induction js generalizing fuel index rows start with
  | nil =>
    change Window eos _ _ at w
    change start + 8 = whole.len at stop
    have env := w.readEnvelope_at aligned rfl (Arrow.StreamWriter.read_eos output.ipc)
    refine ⟨rfl, ?_⟩
    cases fuel <;> simp [Timestamp.readBatches, env, stop, Except.mapError, bind, Except.bind]
  | cons j js ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      let part := p.recordFrame j
      let rest := (js.map p.recordFrame).foldr (· ++ ·) eos
      change Window (part ++ rest) whole start at w
      change start + (part.len + rest.len) = whole.len at stop
      simp only [List.map_cons, List.sum_cons] at total
      have atFrame : Window part whole start := subwindow w (.left .self rest)
      have atTail : Window rest whole (start + part.len) := subwindow w (.right part .self)
      obtain ⟨env, step⟩ := readRecord_int32_at p j caps (fits j) atFrame aligned (rows := rows) (by omega)
      obtain ⟨wf, len, _⟩ := frame_int32_record p j caps (fits j)
      obtain ⟨_, bodySize, _, bodyAligned, _⟩ := packed_int32_record p j
      have next : (start + part.len) % 8 = 0 := by unfold part; omega
      obtain ⟨tailWf, tail⟩ := ih fuel (index + 1) (rows + (p.ipcBatch j).rowCount) (start + part.len)
        (by simpa using room) (by omega) next atTail (by rw [Nat.add_assoc]; exact stop)
      refine ⟨KBytes.wf_append wf tailWf, ?_⟩
      simp only [part] at tail
      rw [Timestamp.readBatches]
      simp only [env, step, Except.mapError, bind, Except.bind, tail, List.map_cons, pure, Except.pure]

theorem readBatches_int32 (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output) :
    p.ipcWire.wf = true ∧
      Timestamp.readBatches output p.ipcWire p.ipcStream.fields output.ipc.batches 0 0
        (8 + p.schemaSize) = .ok p.ipcStream.batches := by
  obtain ⟨_, wf, len, _⟩ := emitSchema_int32 p caps.fields caps.signed caps.metadata
  have aligned : p.schemaFrame.len % 8 = 0 := by
    have h := Arrow.MetadataWriter.Wire.schemaPayload_aligned p.ipcFields
    rw [len, Int32Projection.schemaSize]
    omega
  let js := List.finRange checked.snapshot.metadata.rowGroups.length
  have tail : Window ((js.map p.recordFrame).foldr (· ++ ·) eos) p.ipcWire p.schemaFrame.len := by
    rw [Int32Projection.ipcWire, List.ofFn_eq_map]
    exact .right p.schemaFrame .self
  obtain ⟨tailWf, read⟩ := records p caps fits js p.ipcWire output.ipc.batches 0 0 p.schemaFrame.len
    (by simpa [js] using caps.batches) (by simp [js, Int32Projection.batch, Int32Projection.ipcBatch, List.ofFn_eq_map])
    aligned tail (by rw [Int32Projection.ipcWire, List.ofFn_eq_map]; rfl)
  rw [show p.ipcStream.batches = List.ofFn p.ipcBatch from rfl]
  rw [← len, List.ofFn_eq_map]
  refine ⟨?_, read⟩
  rw [Int32Projection.ipcWire, List.ofFn_eq_map]
  exact KBytes.wf_append wf tailWf

private theorem bind_fields (fs : List Timestamp.Field) (index : Nat)
    (kinds : ∀ f ∈ fs, f.kind = .int32) :
    (((fs.map fun f => (⟨f.name, f.nullable, .primitive .int32⟩ : Arrow.SchemaReader.Field)).zipIdx index).mapM
      fun (f, i) => Timestamp.bindField f i) = .ok fs := by
  induction fs generalizing index with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨name, nullable, kind⟩ := f
    have h : kind = .int32 := kinds ⟨name, nullable, kind⟩ (by simp)
    subst kind
    rw [List.map_cons, List.zipIdx_cons, List.mapM_cons, ih _ (fun _ mem => kinds _ (.tail _ mem))]
    rfl

theorem emit_int32_of_schema (caps : p.PrefixFits output) (fits : ∀ j, p.RecordFits j output)
    (schema : Arrow.SchemaReader.readMessage output.ipc (p.schemaFrame.slice 8 p.schemaSize) =
      .ok ⟨.little, p.ipcStream.fields.map fun f => ⟨f.name, f.nullable, .primitive .int32⟩⟩) :
    Timestamp.Writer.emit output p.ipcStream = .ok p.ipcWire ∧
      Timestamp.readSchema output.ipc p.ipcWire = .ok (p.ipcStream.fields, 8 + p.schemaSize) ∧
      Timestamp.read output p.ipcWire = .ok p.ipcStream := by
  obtain ⟨_, wf, len, header⟩ := emitSchema_int32 p caps.fields caps.signed caps.metadata
  have w : Window p.schemaFrame p.ipcWire 0 := .left .self _
  have env := w.readEnvelope_at rfl wf header
  have slice := w.slice 8 p.schemaSize len.ge
  have bound := bind_fields p.ipcStream.fields 0 (by
    intro f mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    rfl)
  have front : Timestamp.readSchema output.ipc p.ipcWire = .ok (p.ipcStream.fields, 8 + p.schemaSize) := by
    simp only [Nat.zero_add] at slice
    simp [Timestamp.readSchema, env, slice, schema, bound, bind, Except.bind, Except.mapError, pure, Except.pure]
  obtain ⟨whole, batches⟩ := readBatches_int32 p caps fits
  have read : Timestamp.read output p.ipcWire = .ok p.ipcStream := by
    simp [Timestamp.read, whole, front, batches, bind, Except.bind, pure, Except.pure]
  refine ⟨?_, front, read⟩
  have written : Timestamp.Writer.serialize output p.ipcStream = .ok p.ipcWire :=
    serialize_int32_records p caps fits
  simp [Timestamp.Writer.emit, written, read, bind, Except.bind, Except.mapError, pure, Except.pure]

theorem readSchemaMessage_int32 {limits : Arrow.Limits} (width : checked.width ≤ limits.fields)
    (signed : p.schemaSize < 2^31) (cap : p.schemaSize ≤ limits.metadataBytes) :
    Arrow.SchemaReader.readMessage limits (p.schemaFrame.slice 8 p.schemaSize) =
      .ok ⟨.little, p.ipcStream.fields.map fun f => ⟨f.name, f.nullable, .primitive .int32⟩⟩ := by
  have kinds : ∀ f ∈ p.ipcFields, f.type = .int32 := by
    intro f mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    rfl
  have count : p.ipcFields.length = checked.width := List.length_ofFn
  have read := Arrow.MetadataWriter.readSchema_int32 p.ipcFields kinds (count.trans_le width) signed cap
  have len : (Arrow.MetadataWriter.Wire.schemaBytes p.ipcFields 0).len = p.schemaSize :=
    congrArg (48 + ·) (Arrow.MetadataWriter.Wire.schemaPayload_size _)
  rw [Int32Projection.schemaFrame, Arrow.StreamWriter.metadataPrefixWindow (by unfold Int32Projection.schemaSize; omega),
    ← len, read]
  simp only [Int32Projection.ipcStream, fields, Int32Projection.ipcFields, List.map_ofFn]
  rfl

end Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.ToIpc.V2Plain.Writer.Native
