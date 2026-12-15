module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Budget
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc.Record.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered
open V2Double V2Double.Ipc
open V2Double.Ipc.Record (fields Required signed carrier frame)
open Arrow.MetadataWriter hiding wireSize emit
open Float64Schema (Binding)
open Arrow.StreamWriter (Window eos)
open Arrow.RecursiveSchema hiding Schema Limits Error
open Arrow.RecursiveSchema.Stream (Completed pollWith pollRecordWith drainWith)
open Binary.Stream (observer)

variable {o : Output} {s : V2Double.Schema} {gs : List (Scan.Columns s V2Double.Cell)}
  (present : ∀ g ∈ gs, Required g) (h : Bounds o s (cuts gs))

include present h in
private theorem frame_extent (g : Scan.Columns s V2Double.Cell) (mem : g ∈ gs) :
    (frame g).wf = true ∧ (frame g).len = recordSize s.width g.rowCount := by
  have cap := h.records _ (List.mem_map_of_mem mem)
  obtain ⟨ok, len⟩ := V2Int64.Ipc.Record.frame_record (signed g) (Record.required g (present g mem)) cap
  exact ⟨(Arrow.StreamWriter.emitFrame_exact ok).1, len⟩

private theorem header_len :
    (Float64Schema.header (fields s)).len = 8 + Float64Schema.schemaSize (fields s) :=
  congrArg (8 + ·) (Float64Schema.metadata_extent (fields s)).2.1

include present h in
public theorem wire_extent :
    (wire gs).wf = true ∧ (wire gs).len = wireSize s (cuts gs) ∧ (wire gs).len ≤ o.maxBytes := by
  have tail (xs : List (Scan.Columns s V2Double.Cell)) (sub : xs ⊆ gs) :
      (records xs).wf = true ∧ (records xs).len = ((cuts xs).map (recordSize s.width)).sum + 8 := by
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons g xs ih =>
      obtain ⟨ok, n⟩ := frame_extent present h g (sub List.mem_cons_self)
      obtain ⟨wf, size⟩ := ih (fun _ mem => sub (.tail _ mem))
      refine ⟨KBytes.wf_append ok wf, ?_⟩
      change (frame g).len + (records xs).len = recordSize s.width g.rowCount + _ + 8
      rw [n, size, Nat.add_assoc]
      rfl
  obtain ⟨wf, size⟩ := tail gs (by simp)
  have len : (wire gs).len = wireSize s (cuts gs) := by
    change (Float64Schema.header (fields s)).len + (records gs).len = _
    simp only [header_len, size, wireSize, Nat.add_assoc]
  exact ⟨KBytes.wf_append (Float64Schema.header_wf _) wf, len, len ▸ h.bytes⟩

include present h in
private theorem write_frames {input : KBytes} (b : Binding o.arrow.schema.ipc input) (decl : b.fields = fields s) :
    serializeRecords o b gs = .ok (gs.map frame) := by
  have parts (xs : List (Scan.Columns s V2Double.Cell)) (sub : xs ⊆ gs) (n : Nat) :
      Stream.Writer.writeRecordsWith (Binary.Stream.Writer.serializeBatch o.arrow (carrier b))
        n (xs.map physical) = .ok (xs.map frame) := by
    induction xs generalizing n with
    | nil => rfl
    | cons g xs ih =>
      have mem := sub List.mem_cons_self
      have data : Binary.Stream.Writer.serializeBatch o.arrow (carrier b) (physical g) = .ok (frame g) := by
        rw [Record.carrier_eq b decl]
        exact V2Int64.Ipc.Record.serialize_record (signed g) (Record.required g (present g mem))
          (h.records _ (List.mem_map_of_mem mem))
      simp only [List.map_cons, Stream.Writer.writeRecordsWith, data, ih (fun _ m => sub (.tail _ m)), Except.map]
  simp [serializeRecords, decl, parts gs (by simp), Except.mapError]

private theorem subwindow {a b c : KBytes} {i k : Nat} (outer : Window b c i) (inner : Window a b k) :
    Window a c (i + k) := by
  induction outer with
  | self => simpa using inner
  | left _ back ih => exact .left ih back
  | right front _ ih => simpa only [Nat.add_assoc] using Window.right front ih

variable {input : KBytes} (wf : input.wf = true) (b : Binding o.arrow.schema.ipc input)

private theorem poll_record {start : Nat} (f : Batch.Frame o.arrow (carrier b) input start)
    {obs : Binary.Rows.Observation} (read : Batch.readFrame o.arrow (carrier b) input start = .ok f)
    (decoded : observer.decode f = .ok obs) (ordinal fuel : Nat) :
    pollWith observer o.arrow (carrier b) input wf ordinal start (fuel + 1) =
      .yield (Completed.ofFrame ordinal f obs) := by
  rw [Batch.readFrame_of_envelope wf f.envelope] at read
  unfold pollWith
  split <;> rename_i env
  · rw [f.envelope] at env; contradiction
  · cases Except.ok.inj (f.envelope.symm.trans env)
  · cases Arrow.Envelope.metadata.inj (Except.ok.inj (f.envelope.symm.trans env))
    simp only [pollRecordWith, read, decoded]

include present h in
/-- Drain the suffix at its actual cursor. At zero fuel the final EOS
must still be inspected, and its eight bytes must exhaust the input. -/
private theorem drain (decl : b.fields = fields s)
    (xs : List (Scan.Columns s V2Double.Cell)) (sub : xs ⊆ gs)
    (fuel ordinal start : Nat) (acc : List (Completed Binary.Rows.Observation)) (room : xs.length ≤ fuel)
    (aligned : start % 8 = 0) (w : Window (records xs) input start)
    (last : start + (records xs).len = input.len) :
    let result := drainWith observer o.arrow (carrier b) input wf fuel ordinal start acc
    result.1.map Completed.observed = acc.reverse.map Completed.observed ++ xs.map physical ∧
      result.2 = .eos (ordinal + xs.length) (input.len - 8) := by
  induction xs generalizing fuel ordinal start acc with
  | nil =>
    change Window eos _ _ at w
    change start + 8 = input.len at last
    have env := w.readEnvelope_at aligned rfl (Arrow.StreamWriter.read_eos o.arrow.schema.ipc)
    have stop : pollWith observer o.arrow (carrier b) input wf ordinal start fuel = .stop (.eos ordinal start) := by
      unfold pollWith
      split <;> simp_all
    cases fuel <;> simp [drainWith, stop, ← last]
  | cons g xs ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      let part := frame g
      let rest := records xs
      change Window (part ++ rest) input start at w
      change start + (part.len + rest.len) = input.len at last
      have mem := sub List.mem_cons_self
      obtain ⟨f, read, decoded, advance, next⟩ := Record.read_record_at g (present g mem)
        (h.records _ (List.mem_map_of_mem mem)) b decl wf aligned (subwindow w (.left .self rest))
      change observer.decode f = .ok (physical g) at decoded
      have step := poll_record wf b f read decoded ordinal fuel
      let done := Completed.ofFrame ordinal f (physical g)
      change done.next = start + part.len at advance
      have tail := ih (fun _ h => sub (.tail _ h)) fuel (ordinal + 1) done.next (done :: acc) (by simpa using room)
        next (by rw [advance]; exact subwindow w (.right part .self)) (by rw [advance, Nat.add_assoc]; exact last)
      dsimp only
      rw [drainWith, step]
      simpa [List.reverse_cons, done, Completed.ofFrame, Nat.add_assoc, Nat.add_comm 1] using tail

include present h in
public theorem native_groups :
    let input := wire gs
    ∃ (wf : input.wf = true) (b : Binding o.arrow.schema.ipc input),
      Float64Schema.bindSchema o.arrow.schema.ipc input = .ok b ∧
      b.fields = fields s ∧ b.next = 8 + Float64Schema.schemaSize (fields s) ∧
      ∃ done, drainWith observer o.arrow (carrier b) input wf o.arrow.schema.ipc.batches 0 b.next [] =
        (done, .eos gs.length (input.len - 8)) ∧ done.map Completed.observed = gs.map physical := by
  have wf := (wire_extent present h).1
  obtain ⟨b, bound, decl, cursor⟩ := Float64Schema.bind_schema h.schema wf (.left .self _)
  have pos : b.next = (Float64Schema.header (fields s)).len := cursor.trans header_len.symm
  have aligned : b.next % 8 = 0 := by
    have := (Float64Schema.metadata_extent (fields s)).2.2.2
    omega
  have run := drain present h wf b decl gs (by simp) o.arrow.schema.ipc.batches 0 b.next []
    (by simpa [cuts] using h.batches) aligned (by rw [pos]; exact .right _ .self) (by rw [pos]; rfl)
  exact ⟨wf, b, bound, decl, cursor, _, Prod.ext rfl (by simpa only [Nat.zero_add] using run.2), run.1⟩

private theorem recover_groups (xs : List (Scan.Columns s V2Double.Cell)) :
    (xs.map physical).mapM recover = .ok (xs.map batch) := by
  induction xs with
  | nil => rfl
  | cons g xs ih =>
    have one : recover (physical g) = .ok (batch g) := by
      simp only [physical, recover, Record.recover_rows, Except.mapError, bind, Except.bind, pure, Except.pure]
      rfl
    simp only [List.map_cons, List.mapM_cons, one, ih, bind, Except.bind, pure, Except.pure]

include present h in
public theorem read_groups : read o (wire gs) = .ok (fields s, gs.map batch) := by
  obtain ⟨wf, b, bound, decl, _, done, run, values⟩ := native_groups present h
  have cap := (wire_extent present h).2.2
  have counts : (gs.map physical).map (·.rowCount) = cuts gs := by rw [List.map_map]; rfl
  have budget : Arrow.Body.checkBudget o.observation b.fields.length (cuts gs).sum = .ok () := by
    rw [decl]
    simp [fields, Arrow.Body.checkBudget, Output.observation, Nat.not_lt.mpr h.rows, Nat.not_lt.mpr h.cells]
  simp only [V2Double.Ipc.read, Nat.not_lt.mpr cap, ↓reduceIte, bound, run, values, counts, budget,
    recover_groups, Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [decl]

include present h in
public theorem emit_groups : emit o gs = .ok (wire gs) := by
  have ok := (preflight_iff (cuts gs)).mpr ⟨h.batches, h.rows, h.cells, h.bytes⟩
  obtain ⟨b, bound, decl, _⟩ := Float64Schema.bind_schema h.schema (Float64Schema.header_wf _) .self
  have parts := write_frames present h b decl
  simp only [emit, ok, Float64Schema.emit_schema h.schema, bound, parts, Except.mapError, bind, Except.bind]
  change (do
    if (← read o (wire gs)) = (fields s, gs.map batch) then return wire gs
    else throw Failure.mismatch) = .ok _
  rw [read_groups present h]
  simp [bind, Except.bind, pure, Except.pure]

public theorem zero_record (g : Scan.Columns s V2Double.Cell) (zero : g.rowCount = 0) (h : Bounds o s (cuts [g])) :
    emit o [g] = .ok (wire [g]) ∧ read o (wire [g]) = .ok (fields s, [⟨0, []⟩]) ∧
      (wire [g]).len = (wire (s := s) []).len + 8 + V2Int64.Ipc.Record.metadataSize s.width ∧
      wire [g] ≠ wire (s := s) [] := by
  have slots : ∀ c ∈ [g], Required c := by
    intro c hc i _ v hv
    cases List.mem_singleton.mp hc
    have empty := List.length_eq_zero_iff.mp ((g.length_eq i).trans zero)
    rw [empty] at hv
    cases hv
  have len := (wire_extent slots h).2.1
  have no : (wire (s := s) []).len = 8 + Float64Schema.schemaSize (fields s) + 8 :=
    congrArg (· + 8) header_len
  simp [wireSize, cuts, zero, recordSize, V2Int64.Ipc.Record.extent, Arrow.RecursiveSchema.Batch.Writer.padded,
    Arrow.Writer.padding] at len
  have empty : batch g = ⟨0, []⟩ := by simp [batch, Record.observe, AlignedColumns.toRows, zero]
  refine ⟨emit_groups slots h, ?_, by omega, ?_⟩
  · simpa only [List.map_cons, List.map_nil, empty] using read_groups slots h
  intro eq
  rw [eq] at len
  omega

variable {l : V2Double.Limits} {r : V2Double.Root}

public theorem convert_file (f : File l r) (bounds : Bounds o f.schema (f.metadata.rowGroups.map (·.numRows.toNat))) :
    let bytes := wire f.groups
    let bs := f.groups.map batch
    convert l o f.schema f.bytes = .ok bytes ∧ read o bytes = .ok (fields f.schema, bs) ∧
      bs.map Batch.count = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      bs.flatMap Batch.rows = f.denote.rows.map List.ofFn ∧
      bytes.len = wireSize f.schema (f.metadata.rowGroups.map (·.numRows.toNat)) ∧ bytes.len ≤ o.maxBytes := by
  have count : cuts f.groups = f.metadata.rowGroups.map (·.numRows.toNat) := f.counts.1
  have caps : Bounds o f.schema (cuts f.groups) := count ▸ bounds
  have slots : ∀ g ∈ f.groups, Required g := fun g mem i => f.required g mem i
  obtain ⟨_, len, limit⟩ := wire_extent slots caps
  rw [count] at len
  refine ⟨?_, read_groups slots caps, ?_, flatten f, len, limit⟩
  · unfold convert
    rw [f.readAll_eos.1]
    exact emit_groups slots caps
  · simpa [cuts, batch, List.map_map, Function.comp_def] using count

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Double.Ipc
