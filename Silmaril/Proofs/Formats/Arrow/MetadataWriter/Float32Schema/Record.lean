module

public import Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.Writer.Packed.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Record.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms

namespace Silmaril.Proofs.Formats.Arrow.MetadataWriter.Float32Schema

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.MetadataWriter.Float32Schema

variable {rows : Nat} {cs : List Words} {l : ObservationLimits}

public theorem column_bits (c : Words) :
    c.column.values.emit = c.parts ∧ c.column.node = c.node ∧ c.column.field = carrier c.field := by
  have mask : Option.isSome ∘ Option.map UInt32.toInt32 = Option.isSome := by funext x; cases x <;> rfl
  have nulls : Option.isNone ∘ Option.map UInt32.toInt32 = Option.isNone := by funext x; cases x <;> rfl
  have bits : (fun x : Option Int32 => (x.getD 0).toUInt32.toNat) ∘ Option.map UInt32.toInt32 =
      (fun x : Slot => (x.getD 0).toNat) := by funext x; cases x <;> rfl
  simp only [Words.column, Words.parts, Words.node, carrier, Writer.NamedColumn.node, Writer.NamedColumn.field,
    Writer.ColumnValues.emit, Writer.bufferParts, Writer.ColumnValues.encode, Writer.ColumnValues.type,
    Writer.ColumnValues.nullCount, Writer.ColumnValues.length, Writer.emitBitmap, List.map_map, List.countP_map,
    List.length_map, mask, nulls, bits, and_self]

public theorem slot_bits (c : Words) (i : Nat) (hi : i < c.slots.length) :
    Body.validAt (Writer.emitBitmap c.slots) i = some c.slots[i].isSome ∧
    (Writer.emitWords 4 (c.slots.map fun x => (x.getD 0).toNat)).readLE (4 * i) 4 =
      some (c.slots[i].getD 0).toNat := by
  refine ⟨Writer.emitBitmap_valid _ _ hi, ?_⟩
  rw [Writer.readLE_emitWords _ _ _ (by simpa using hi), List.getElem_map,
    Nat.mod_eq_of_lt (show (c.slots[i].getD 0).toNat < 256^4 from UInt32.toNat_lt _)]

private theorem fields (rows : Nat) (cs : List Words) :
    (batch rows cs).fields = (cs.map Words.field).map carrier := by
  simp only [batch, Writer.BatchInput.fields, List.map_map, Function.comp_def, (column_bits _).2.2]

private theorem pieces_wf (cs : List Words) : ∀ b ∈ cs.flatMap Words.parts, b.wf = true := by
  intro b mem
  obtain ⟨c, _, h⟩ := List.mem_flatMap.mp mem
  simp only [Words.parts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact Writer.emitWords_wf _ _

private theorem sizes (h : Shape rows cs) :
    (cs.flatMap Words.parts).length = 2 * cs.length ∧
    (batch rows cs).bodySize = cs.length * extent rows ∧
    (packed cs).2.len = cs.length * extent rows := by
  unfold packed
  rw [Writer.packBuffers_length]
  unfold batch Writer.BatchInput.bodySize
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have n := (h c (.head _)).1
    obtain ⟨count, expected, actual⟩ := ih (fun t m => h t (.tail _ m))
    simp only [List.flatMap_cons, List.map_cons, List.length_cons, List.map_append, List.sum_append,
      List.length_append, count, expected, actual, Nat.succ_mul]
    simp [Words.parts, Words.column, Writer.emitBitmap_length, Writer.emitWords_length,
      Writer.ColumnValues.bufferSizes, n, extent] <;> omega

private theorem admitted (h : Shape rows cs) (caps : RecordBounds l cs.length rows) :
    Writer.Admitted l (batch rows cs) := by
  have size := (sizes h).2.1
  refine ⟨by simpa [batch] using caps.fields, caps.rowsCap, ?_, ?_, ?_, size ▸ caps.body,
    caps.signedRows, size ▸ caps.signedBody⟩
  · simp [batch, Body.checkBudget, Nat.not_lt.mpr caps.totalRows, Nat.not_lt.mpr caps.cells]
  · intro col mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    obtain ⟨n, present⟩ := h c hc
    rw [(column_bits c).2.1, (column_bits c).2.2]
    refine ⟨n, Nat.le_trans List.countP_le_length (Nat.le_of_eq n), fun req => List.countP_eq_zero.mpr ?_⟩
    intro v hv
    have := present req v hv
    cases v <;> simp_all
  · intro col mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact trivial

private theorem physical (h : Shape rows cs) (caps : RecordBounds l cs.length rows) :
    ∃ f, Writer.emitBatch l (batch rows cs) = .ok f ∧
      f.metadata = ⟨rows, cs.map Words.node, (packed cs).1⟩ ∧ f.body = (packed cs).2 := by
  have ok := admitted h caps
  obtain ⟨f, written, _⟩ := Writer.emitBatch_of_admitted _ _ ok
  refine ⟨f, written, ?_⟩
  simp only [Writer.emitBatch, (Writer.checkInput_iff _ _).mpr ok, bind, Except.bind] at written
  simp only [batch, List.flatMap_map, List.map_map, Function.comp_def, (column_bits _).1,
    (column_bits _).2.1] at written
  unfold validateBatch at written
  split at written
  · cases Except.ok.inj written
    exact ⟨rfl, rfl⟩
  · contradiction

private theorem framed (h : Shape rows cs) (caps : RecordBounds l cs.length rows) :
    StreamWriter.emitFrame l.ipc (record rows cs) (packed cs).2 = .ok (frame rows cs) ∧
      (frame rows cs).len = 8 + (104 + 48 * cs.length) + cs.length * extent rows := by
  obtain ⟨parts, _, len⟩ := sizes h
  have count : (packed cs).1.length = 2 * cs.length := (Writer.packBuffers_count _ _).trans parts
  have aligned : (packed cs).2.len % 8 = 0 := Writer.packBuffers_aligned _ _
  have wf : (packed cs).2.wf = true := Writer.packBuffers_wf _ _ (pieces_wf cs)
  have small : (packed cs).2.len < 2^63 := len ▸ caps.signedBody
  have body : (packed cs).2.len ≤ l.ipc.bodyBytes := len ▸ caps.body
  have checked : StreamWriter.checkBody l.ipc (record rows cs) (packed cs).2 = .ok () := by
    simp [StreamWriter.checkBody, record, wf, aligned, Nat.not_lt.mpr body]
  have nodes : (cs.map Words.node).any (fun n => n.length ≥ 2^63 || n.nullCount ≥ 2^63) = false := by
    apply List.any_eq_false.mpr
    intro n mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    have n : c.node.length < 2^63 := by change c.slots.length < _; rw [(h c hc).1]; exact caps.signedRows
    have nulls : c.node.nullCount ≤ c.node.length := List.countP_le_length
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have buffers : (packed cs).1.any (fun b => b.offset ≥ 2^63 || b.length ≥ 2^63) = false := by
    apply List.any_eq_false.mpr
    intro b mem
    have bound : b.offset + b.length ≤ (packed cs).2.len := ((Writer.packBuffers_fits _).mem_fits mem).2.2
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have maxBuffers : (packed cs).1.length ≤ 3 * l.ipc.fields := by have := caps.fields; omega
  have domain : MetadataWriter.checkDomain l.ipc (record rows cs) = .ok () := by
    simp only [MetadataWriter.checkDomain, record, List.length_map, Nat.not_le.mpr small,
      Nat.not_le.mpr caps.signedRows, Nat.not_lt.mpr caps.rowsCap, Nat.not_lt.mpr caps.fields,
      Nat.not_lt.mpr maxBuffers, nodes, buffers, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      pure, Except.pure]
  have size : MetadataWriter.wireSize (record rows cs) = 104 + 48 * cs.length := by
    simp only [MetadataWriter.wireSize, record, MetadataWriter.Wire.batchSize, List.length_map, count]
    omega
  have serialized : MetadataWriter.serialize l.ipc (record rows cs) = .ok (MetadataWriter.encode (record rows cs)) := by
    simp only [MetadataWriter.serialize, domain, size, Nat.not_lt.mpr caps.metadata,
      Nat.not_le.mpr caps.signedMetadata, ↓reduceIte]
  have emitted := MetadataWriter.emit_of_serialize_of_readback serialized
    (MetadataWriter.readMessage_record_of_serialize serialized)
  have ok : StreamWriter.emitFrame l.ipc (record rows cs) (packed cs).2 = .ok (frame rows cs) :=
    StreamWriter.emitFrame_of_metadata checked emitted
  refine ⟨ok, ?_⟩
  rw [(StreamWriter.emitFrame_exact ok).2.1, size, record, len]

public theorem frame_wf (shape : Shape rows cs) (caps : RecordBounds l cs.length rows) :
    (frame rows cs).wf = true :=
  (StreamWriter.emitFrame_exact (framed shape caps).1).1

public theorem emit_record {input : KBytes} (b : Binding l.ipc input) (matchFields : cs.map Words.field = b.fields)
    (shape : Shape rows cs) (caps : RecordBounds l cs.length rows) :
    emitRecord l b rows cs = .ok (frame rows cs) ∧
      (frame rows cs).len = 8 + (104 + 48 * cs.length) + cs.length * extent rows := by
  obtain ⟨f, written, md, data⟩ := physical shape caps
  obtain ⟨ok, len⟩ := framed shape caps
  refine ⟨?_, len⟩
  simp only [emitRecord, StreamWriter.emitRecord, fields, matchFields, ne_eq, not_true_eq_false,
    ↓reduceIte, written, bind, Except.bind, md, data]
  exact ok

private def asWord (x : Slot) := x.map (fun v => Value.int32 v.toInt32)

private theorem observed (rows : Nat) (cs : List Words) :
    (batch rows cs).observe = (observe rows cs).map (List.map asWord) := by
  induction cs with
  | nil => simp [batch, Writer.BatchInput.observe, Body.rowsOfColumns, observe]
  | cons c cs ih =>
    change List.zipWith List.cons c.column.values.observe (batch rows cs).observe =
      (List.zipWith List.cons c.slots (observe rows cs)).map (List.map asWord)
    have col : c.column.values.observe = c.slots.map asWord := by
      simp only [Words.column, Writer.ColumnValues.observe, List.map_map]
      congr 1
      funext x
      cases x <;> rfl
    rw [col, ih, List.zipWith_map, List.map_zipWith]
    rfl

private theorem restored (xs : List (List Slot)) :
    (xs.map (List.map asWord)).mapM (List.mapM recover) = .ok xs := by
  have slot (x : Slot) : recover (asWord x) = .ok x := by cases x <;> rfl
  have row (ys : List Slot) : (ys.map asWord).mapM recover = .ok ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [slot, ih, bind, Except.bind, pure, Except.pure]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [row, ih, bind, Except.bind, pure, Except.pure]

public theorem read_record_at {input : KBytes} (b : Binding l.ipc input)
    (matchFields : cs.map Words.field = b.fields) (shape : Shape rows cs) (caps : RecordBounds l cs.length rows)
    {start : Nat} (w : StreamWriter.Window (frame rows cs) input start) (aligned : start % 8 = 0) :
    let next := start + (frame rows cs).len
    next % 8 = 0 ∧ (observe rows cs).length = rows ∧
    ∃ f : BatchFrame (b.fields.map carrier), f.metadata.rowCount = rows ∧
      decode l b f = .ok (observe rows cs) ∧
      ∀ fuel reversed, Stream.readBatches l.ipc input (b.fields.map carrier) (fuel + 1) start reversed =
        Stream.readBatches l.ipc input (b.fields.map carrier) fuel next (f :: reversed) := by
  obtain ⟨physical, written, exactMD, data⟩ := physical shape caps
  have ok : StreamWriter.emitFrame l.ipc ⟨.recordBatch physical.metadata, physical.body.len⟩
      physical.body = .ok (frame rows cs) := by
    rw [exactMD, data]
    exact (framed shape caps).1
  obtain ⟨raw, f, _, len, pad, env, md, body, validated, count, decoded, n⟩ :=
    StreamWriter.emitBatchFrame_at written ok w aligned
  rw [observed, List.length_map] at n
  refine ⟨by omega, n, ?_⟩
  unfold decode
  rw [← matchFields, ← fields rows cs]
  refine ⟨f, count, ?_, ?_⟩
  · rw [decoded, observed]
    exact restored _
  intro fuel rev
  rw [Stream.readBatches, env]
  simp only [bind, Except.bind, md, body, validated, len, ← Nat.add_assoc]

private theorem offsets (h : Shape rows cs) (i : Nat) (hi : i < cs.length) (start : Nat) :
    let base := start + i * extent rows
    let v := (rows + 7) / 8
    let bs := (Writer.packBuffers start (cs.flatMap Words.parts)).1
    bs[2 * i]? = some ⟨base, v⟩ ∧ bs[2 * i + 1]? = some ⟨base + v + Writer.padding v, 4 * rows⟩ := by
  induction cs generalizing i start with
  | nil => simp at hi
  | cons c cs ih =>
    have size := (h c (.head _)).1
    simp only [List.flatMap_cons, Words.parts, List.cons_append, List.nil_append, Writer.packBuffers,
      Writer.emitBitmap_length, Writer.emitWords_length, List.length_map, size]
    cases i with
    | zero => simp
    | succ i =>
      have next := ih (fun t m => h t (.tail _ m)) i (by simpa using hi) (start + extent rows)
      simp only [Nat.mul_succ, List.getElem?_cons_succ, Nat.succ_mul i]
      rw [show start + (i * extent rows + extent rows) = start + extent rows + i * extent rows by omega]
      simpa only [extent, Nat.add_assoc] using next

public theorem buffers_at (h : Shape rows cs) (i : Nat) (hi : i < cs.length) :
    let base := i * extent rows
    let v := (rows + 7) / 8
    let bs := (packed cs).1
    bs[2 * i]? = some ⟨base, v⟩ ∧ bs[2 * i + 1]? = some ⟨base + v + Writer.padding v, 4 * rows⟩ ∧
      base % 8 = 0 ∧ (base + v + Writer.padding v) % 8 = 0 := by
  have pos := offsets h i hi 0
  simp only [Nat.zero_add] at pos
  have v := Writer.padding_aligned ((rows + 7) / 8)
  have val := Writer.padding_aligned (4 * rows)
  have pad : extent rows % 8 = 0 := by simp only [extent]; omega
  have base : (i * extent rows) % 8 = 0 := by rw [Nat.mul_mod, pad, Nat.mul_zero]
  exact ⟨pos.1, pos.2, base, by omega⟩

public theorem packed_exact (cs : List Words) :
    Writer.PackedWire (packed cs).2.toList 0 (cs.flatMap Words.parts) (packed cs).1 :=
  Writer.packBuffers_exact _ (pieces_wf cs)

end Silmaril.Proofs.Formats.Arrow.MetadataWriter.Float32Schema
