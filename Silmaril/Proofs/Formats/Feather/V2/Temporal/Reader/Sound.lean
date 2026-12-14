module

public import Silmaril.Formats.Feather.V2.Temporal.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Defs
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.MixedFlat.Timestamp.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Thms
import Silmaril.Formats.ColumnarTimestamp.Wire.Thms
import Silmaril.Numeric.Timestamp.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Reader

open Silmaril.Formats Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Reader

private theorem bind_ok {α β ε : Type} {x : Except ε α} {k : α → Except ε β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem unmap {α ε δ : Type} {x : Except ε α} {wrap : ε → δ} {a : α}
    (h : x.mapError wrap = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

private theorem binding {f : SchemaReader.Field} {g : MixedFlat.Timestamp.Field} {i : Nat}
    (h : MixedFlat.Timestamp.bindField f i = .ok g) : FieldWire f g := by
  obtain ⟨name, nullable, kind⟩ := f
  cases kind with
  | primitive ty =>
    cases ty <;> cases Except.ok.inj h
    · exact .int32
    · exact .utf8
  | date _ => contradiction
  | timestamp u zone =>
    by_cases ok : TimestampStream.Ordered.supportedTimezone zone = true
    · simp [MixedFlat.Timestamp.bindField, ok, bind, Except.bind, pure, Except.pure] at h
      subst g
      apply FieldWire.timestamp
      simpa [TimestampStream.Ordered.supportedTimezone] using ok
    · simp [MixedFlat.Timestamp.bindField, ok, bind, Except.bind] at h

private theorem bindings {fs : List SchemaReader.Field} {gs : List MixedFlat.Timestamp.Field} {i : Nat}
    (h : (fs.zipIdx i).mapM (fun (f, j) => MixedFlat.Timestamp.bindField f j) = .ok gs) :
    List.Forall₂ FieldWire fs gs := by
  induction fs generalizing gs i with
  | nil => cases Except.ok.inj h; exact .nil
  | cons f fs ih =>
    rw [List.zipIdx_cons, List.mapM_cons] at h
    obtain ⟨_, first, h⟩ := bind_ok h
    obtain ⟨_, rest, h⟩ := bind_ok h
    cases Except.ok.inj h
    exact .cons (binding first) (ih rest)

-- Recover the original signed words, even behind null bits.
private theorem words {b : TimestampBatch.Binding} {n : Nat} {bytes : Bytes}
    {ticks : List (TimestampBatch.Value b)} (read : b.metadata.decodeBufferLE n bytes = .ok ticks) :
    ∃ ws : List Int64, ws.length = n ∧ bytes = Parquet.Plain.encodeInt64 ws ∧
      ticks = ws.map b.metadata.decode := by
  obtain ⟨len, encoded⟩ := ColumnarTimestamp.Wire.encodeLE_decodeLE read
  unfold ColumnarTimestamp.Arrow.Metadata.decodeBufferLE ColumnarTimestamp.Wire.decodeLE at read
  cases eq : Parquet.Plain.decodeInt64 n bytes with
  | error => simp [eq, Except.map] at read
  | ok ws =>
    rw [eq] at read
    have values : ticks = ws.map b.metadata.decode := (Except.ok.inj read).symm
    rw [values, List.length_map] at len
    have restore (xs : List Int64) :
        (xs.map b.metadata.decode).mapM (fun x => x.toInt64 b.metadata.unit) = .ok xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.map_cons, List.mapM_cons, ih]
        simp [ColumnarTimestamp.Arrow.Metadata.decode, bind, Except.bind, pure, Except.pure]
    rw [values, ColumnarTimestamp.Wire.encodeLE, restore] at encoded
    exact ⟨ws, len, (Except.ok.inj encoded).symm, values⟩

private theorem tick_wire {l : Limits} {s : KBytes} {b : TimestampBatch.Binding}
    {rows : Nat} {node : FieldNode} {bitmap data : Buffer} {slots : TimestampBatch.Column b}
    (read : TimestampBatch.decodeBatch l b
      (TimestampStream.Ordered.columnMessage rows s.len node bitmap data) s = .ok slots) :
    BuffersFit s.len 0 [bitmap, data] ∧
      Nonempty (TickWire s b node bitmap data (TimestampBatch.Writer.tickCounts slots)) := by
  obtain ⟨v, ts, checked, decoded, bits, _, nulls⟩ := TimestampBatch.decodeBatch_sound read
  obtain ⟨_, _, _, _, _, _, header, nodes, buffers, _, fit, _, _, validity, extent, rfl⟩ :=
    TimestampBatch.batchView_layout checked
  cases MessageHeader.recordBatch.inj header
  cases (List.cons.inj nodes).1
  obtain ⟨a, rest⟩ := List.cons.inj buffers
  cases a
  cases (List.cons.inj rest).1
  obtain ⟨ws, len, payload, rfl⟩ := words decoded
  exact ⟨fit, ⟨⟨ws, slots, len, extent, payload, validity, bits, nulls, rfl⟩⟩⟩

private theorem primitive {α : Type} {inject : α → Value} {extract : Value → Option α}
    (inverse : ∀ x y, extract x = some y → inject y = x)
    {xs : Column} {ys : List (Option α)}
    (h : xs.mapM (MixedFlat.Timestamp.primitiveSlot extract) = .ok ys) :
    ys.map (Option.map inject) = xs := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, head, h⟩ := bind_ok h
    obtain ⟨_, tail, h⟩ := bind_ok h
    cases Except.ok.inj h
    rw [List.map_cons, ih tail]
    cases x with
    | none => cases Except.ok.inj head; rfl
    | some v =>
      cases eq : extract v <;> simp [MixedFlat.Timestamp.primitiveSlot, eq] at head
      subst y
      simp [inverse _ _ eq]

private theorem column {l : Limits} {s : KBytes} {f : MixedFlat.Timestamp.Field} {rows : Nat}
    {g : MixedFlat.Group rows} {c : MixedFlat.Timestamp.Column}
    (h : MixedFlat.Timestamp.readColumn l s f g = .ok c) : ColumnWire s f g c := by
  obtain ⟨name, nullable, kind⟩ := f
  cases kind <;> simp only [MixedFlat.Timestamp.readColumn, MixedFlat.Timestamp.Field.layout] at h
  case timestamp m =>
    split at h <;> try contradiction
    rename_i bitmap data pair
    obtain ⟨slots, decoded, h⟩ := bind_ok h
    cases Except.ok.inj h
    exact ⟨bitmap, data, pair, tick_wire decoded⟩
  all_goals
    split at h <;> try contradiction
    rename_i buffers next
    obtain ⟨xs, read, h⟩ := bind_ok h
    obtain ⟨ys, mapped, h⟩ := bind_ok h
    cases Except.ok.inj h
    refine ⟨buffers, next, ?_⟩
    rw [primitive (h := mapped)]
    · exact (Body.readColumn_iff ..).mp read
    · intro x y eq
      cases x <;> simp_all

private theorem columns {l : Limits} {s : KBytes} {fs : List MixedFlat.Timestamp.Field} {rows : Nat}
    {gs : List (MixedFlat.Group rows)} {cs : List MixedFlat.Timestamp.Column} {i : Nat}
    (h : MixedFlat.Timestamp.readColumns l s i fs gs = .ok cs) : ColumnsWire s fs gs cs := by
  induction fs generalizing i gs cs with
  | nil =>
    cases gs with
    | nil => cases Except.ok.inj h; exact .nil
    | cons => contradiction
  | cons f fs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      rw [MixedFlat.Timestamp.readColumns] at h
      obtain ⟨_, head, h⟩ := bind_ok h
      obtain ⟨_, tail, h⟩ := bind_ok h
      cases Except.ok.inj h
      exact .cons (column (unmap head)) (ih tail)

private theorem row_bound {l : ObservationLimits} {fs : List MixedFlat.Field}
    {m : MixedFlat.Metadata} {body : KBytes} {p : MixedFlat.Plan fs m body}
    (h : MixedFlat.bindBatch {observation := l} fs m body = .ok p) : m.batch.rowCount ≤ l.ipc.rows := by
  by_contra large
  simp [MixedFlat.bindBatch, p.source, p.extent, Nat.lt_of_not_ge large] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> contradiction

private theorem record {l : ObservationLimits} {input : KBytes} {fields : List MixedFlat.Timestamp.Field}
    {prior : Nat} {block : FileBlock} {batch : MixedFlat.Timestamp.Batch}
    (wf : input.wf = true) (h : readBlock l input fields prior block = .ok batch) :
    Nonempty (RecordWire l.ipc input fields block batch) ∧
      prior + batch.rowCount ≤ l.totalRows ∧ fields.length * (prior + batch.rowCount) ≤ l.totalCells := by
  unfold readBlock at h
  obtain ⟨env, prefixRead, h⟩ := bind_ok h
  cases env with
  | eos => contradiction
  | metadata size =>
    dsimp only at h
    split at h <;> try contradiction
    rename_i length
    obtain ⟨msg, parsed, h⟩ := bind_ok h
    split at h <;> try contradiction
    rename_i extent
    obtain ⟨⟨result, stop⟩, native, h⟩ := bind_ok h
    cases Except.ok.inj h
    have metadata := unmap parsed
    unfold MixedFlat.Timestamp.readRecord at native
    obtain ⟨other, same, native⟩ := bind_ok native
    cases Except.ok.inj (metadata.symm.trans (unmap same))
    obtain ⟨header, len⟩ := msg
    cases header with
    | schema => contradiction
    | recordBatch rec =>
      have full : len = block.bodyLength := not_not.mp extent
      have sizeEq : size = block.metadataLength - 8 := by omega
      have start : block.offset + 8 + size = block.offset + block.metadataLength := by omega
      obtain ⟨body, read, native⟩ := bind_ok native
      obtain ⟨_, budget, native⟩ := bind_ok native
      obtain ⟨decoded, ok, native⟩ := bind_ok native
      have eq := (Prod.mk.inj (Except.ok.inj native)).1
      subst decoded
      obtain ⟨plan, admitted, count, slots⟩ := MixedFlat.Timestamp.readParsed_wire ok
      have limit := row_bound admitted
      have layout := plan.ordered
      have fit := (readBody_iff ..).mp (unmap read)
      rw [start] at fit
      have cells := columns slots
      have cap := unmap budget
      simp [Body.checkBudget] at cap
      refine ⟨?_, ?_⟩
      · subst len
        subst size
        rw [← plan.extent] at layout
        obtain ⟨_, _, bounded, _, rfl⟩ := fit
        exact ⟨⟨rec, (readEnvelope_iff _ _ _ _ wf).mp (unmap prefixRead), metadata, bounded,
          limit, count, layout, plan.assignment, cells⟩⟩
      · rw [count]
        split at cap <;> try contradiction
        split at cap <;> first | contradiction | omega

private theorem records {l : ObservationLimits} {input : KBytes} {fields : List MixedFlat.Timestamp.Field}
    {index prior : Nat} {bs : List FileBlock} {xs : List MixedFlat.Timestamp.Batch}
    (wf : input.wf = true) (rows : prior ≤ l.totalRows) (cells : fields.length * prior ≤ l.totalCells)
    (h : readBlocks l input fields index prior bs = .ok xs) :
    List.Forall₂ (fun b x => Nonempty (RecordWire l.ipc input fields b x)) bs xs ∧
      prior + (xs.map MixedFlat.Timestamp.Batch.rowCount).sum ≤ l.totalRows ∧
      fields.length * (prior + (xs.map MixedFlat.Timestamp.Batch.rowCount).sum) ≤ l.totalCells := by
  induction bs generalizing index prior xs with
  | nil => cases Except.ok.inj h; exact ⟨.nil, rows, cells⟩
  | cons b bs ih =>
    rw [readBlocks] at h
    obtain ⟨x, head, h⟩ := bind_ok h
    obtain ⟨tail, rest, h⟩ := bind_ok h
    cases Except.ok.inj h
    obtain ⟨wire, r, c⟩ := record wf (unmap head)
    obtain ⟨ws, enough⟩ := ih r c rest
    exact ⟨.cons wire ws, by simpa [Nat.add_assoc] using enough⟩

public theorem sound {limits : ObservationLimits} {input : KBytes} {t : MixedFlat.Timestamp.Stream}
    (h : Reader.read limits input = .ok t) : Rel limits input t := by
  unfold Reader.read at h
  obtain ⟨span, spanRead, h⟩ := bind_ok h
  obtain ⟨footer, footerRead, h⟩ := bind_ok h
  obtain ⟨env, envRead, h⟩ := bind_ok h
  cases env with
  | eos => contradiction
  | metadata size =>
    dsimp only at h
    split at h <;> try contradiction
    rename_i batchLimit
    split at h <;> try contradiction
    rename_i fits
    obtain ⟨marker, tail, h⟩ := bind_ok h
    cases marker with
    | metadata => contradiction
    | eos =>
      obtain ⟨schema, embedded, h⟩ := bind_ok h
      split at h <;> try contradiction
      rename_i same
      split at h <;> try contradiction
      rename_i little
      split at h <;> try contradiction
      rename_i fieldLimit
      obtain ⟨fields, bound, h⟩ := bind_ok h
      obtain ⟨batches, read, h⟩ := bind_ok h
      cases Except.ok.inj h
      cases not_not.mp same
      have fs := bindings (unmap bound)
      obtain ⟨rs, r, c⟩ := records span.source (Nat.zero_le _) (by simp) read
      obtain ⟨start, padding, stop, length, domain, budget, _⟩ :=
        FileReader.readFooterSpan_verified (unmap spanRead)
      exact ⟨{
        span := span, leading := start, padding := padding, trailing := stop,
        lengthWord := length, signedLength := domain, footerLimit := budget,
        footer := footer, footerMetadata := unmap footerRead, schemaSize := size,
        schemaPrefix := (readEnvelope_iff _ _ _ _ span.source).mp (unmap envRead),
        schemaMetadata := unmap embedded, little := not_not.mp little, fields := fs,
        blocks := not_not.mp fits, eos := (readEnvelope_iff _ _ _ _ span.source).mp (unmap tail),
        fieldLimit := fs.length_eq.ge.trans (Nat.le_of_not_gt fieldLimit),
        batchLimit := Nat.le_of_not_gt batchLimit,
        rowLimit := by simpa using r, cellLimit := by simpa using c, records := rs }⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Reader
