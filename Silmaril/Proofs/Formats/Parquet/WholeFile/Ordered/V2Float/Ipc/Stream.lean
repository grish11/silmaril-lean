module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc.Observation
import Silmaril.Formats.Arrow.MetadataWriter.Float32Schema.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Float.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Float Parquet.WholeFile.Ordered.V2Float.Ipc
open Arrow.MetadataWriter hiding wireSize emit
open Float32Schema (carrier Binding)
open Arrow.StreamWriter (Window eos)

variable {o : Output} {s : Schema} {gs : List (Scan.Columns s Cell)}

public theorem preflight_iff (ns : List Nat) :
    preflight o s ns = .ok () ↔ ns.length ≤ o.arrow.ipc.batches ∧
      ns.sum ≤ o.arrow.totalRows ∧ s.width * ns.sum ≤ o.arrow.totalCells ∧ wireSize s ns ≤ o.maxBytes := by
  by_cases b : o.arrow.ipc.batches < ns.length
  · simp [preflight, b, Nat.not_le.mpr b, bind, Except.bind, throw, throwThe]
  by_cases r : o.arrow.totalRows < ns.sum
  · simp [preflight, Arrow.Body.checkBudget, b, r, Nat.not_le.mpr r, Except.mapError, bind, Except.bind]
  by_cases c : o.arrow.totalCells < s.width * ns.sum
  · simp [preflight, Arrow.Body.checkBudget, b, r, c, Nat.not_le.mpr c, Except.mapError, bind, Except.bind]
  simp [preflight, Arrow.Body.checkBudget, b, r, c, Nat.le_of_not_gt b, Nat.le_of_not_gt r, Nat.le_of_not_gt c,
    Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem le_total {n : Nat} {ns : List Nat} (mem : n ∈ ns) : n ≤ ns.sum := by
  induction ns with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | more
    · simp
    · exact Nat.le_trans (ih more) (by simp)

public theorem record_bounds (h : Bounds o s (cuts gs)) (g : Scan.Columns s Cell) (mem : g ∈ gs) :
    Float32Schema.RecordBounds o.arrow (columns g).length g.rowCount := by
  have atCut : g.rowCount ∈ cuts gs := List.mem_map_of_mem mem
  have n := le_total atCut
  have per := h.records _ atCut
  simp only [columns, List.length_ofFn]
  exact ⟨by simpa [fields] using h.schema.fields, per.rows, per.signedRows, Nat.le_trans n h.rows,
    Nat.le_trans (Nat.mul_le_mul_left _ n) h.cells, per.metadata, per.signedMetadata, per.body, per.signedBody⟩

variable (present : ∀ g ∈ gs, Required g) (h : Bounds o s (cuts gs))

include present h in
private theorem emit_frames {input : KBytes} (b : Binding o.arrow.ipc input) (decl : b.fields = fields s)
    (xs : List (Scan.Columns s Cell)) (sub : xs ⊆ gs) :
    (xs.mapM fun g => Float32Schema.emitRecord o.arrow b g.rowCount (columns g)) = .ok (xs.map frame) ∧
      (records xs).wf = true ∧ (records xs).len = ((cuts xs).map (recordSize s.width)).sum + 8 := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons g xs ih =>
    obtain ⟨rest, wf, size⟩ := ih (fun _ mem => sub (.tail _ mem))
    have mem := sub List.mem_cons_self
    have slots := shape g (present g mem)
    have caps := record_bounds h g mem
    obtain ⟨written, len⟩ := Float32Schema.emit_record b ((declarations g).trans decl.symm) slots caps
    refine ⟨?_, KBytes.wf_append (Float32Schema.frame_wf slots caps) wf, ?_⟩
    · simp only [List.mapM_cons, List.map_cons, written, rest, bind, Except.bind, pure, Except.pure]
      rfl
    · change (frame g).len + (records xs).len = recordSize s.width g.rowCount + _ + 8
      rw [size, frame, len]
      simp only [columns, List.length_ofFn, recordSize, Nat.add_assoc]
      rfl

private theorem header_len :
    (Float32Schema.header (fields s)).len = 8 + Float32Schema.schemaSize (fields s) := by
  change 8 + (Float32Schema.metadata _).len = _
  rw [(Float32Schema.metadata_extent _).2.1]

include present h in
public theorem wire_extent :
    (wire gs).wf = true ∧ (wire gs).len = wireSize s (cuts gs) ∧ (wire gs).len ≤ o.maxBytes := by
  have wf := Float32Schema.header_wf (fields s)
  obtain ⟨b, _, decl, _⟩ := Float32Schema.bind_schema h.schema wf .self
  obtain ⟨_, rest, size⟩ := emit_frames present h b decl gs (by simp)
  have len : (wire gs).len = wireSize s (cuts gs) := by
    change (Float32Schema.header (fields s)).len + (records gs).len = _
    simp only [header_len, size, wireSize, Nat.add_assoc]
  exact ⟨KBytes.wf_append wf rest, len, len ▸ h.bytes⟩

private theorem subwindow {a b c : KBytes} {i j : Nat} (outer : Window b c i) (inner : Window a b j) :
    Window a c (i + j) := by
  induction outer with
  | self => simpa using inner
  | left _ back ih => exact .left ih back
  | right front _ ih => simpa only [Nat.add_assoc] using Window.right front ih

include present h in
private theorem drain {input : KBytes} (b : Binding o.arrow.ipc input) (decl : b.fields = fields s)
    (xs : List (Scan.Columns s Cell)) (sub : xs ⊆ gs)
    (fuel start : Nat) (acc : List (Arrow.BatchFrame (b.fields.map carrier))) (room : xs.length ≤ fuel)
    (aligned : start % 8 = 0) (w : Window (records xs) input start)
    (last : start + (records xs).len = input.len) :
    ∃ fs, Arrow.Stream.readBatches o.arrow.ipc input (b.fields.map carrier) fuel start acc =
        .ok (acc.reverse ++ fs) ∧
      fs.map (·.metadata.rowCount) = cuts xs ∧ fs.mapM (decode o b) = .ok (xs.map batch) := by
  induction xs generalizing fuel start acc with
  | nil =>
    change Window eos _ _ at w
    change start + 8 = input.len at last
    have env := w.readEnvelope_at aligned rfl (Arrow.StreamWriter.read_eos o.arrow.ipc)
    refine ⟨[], ?_, rfl, rfl⟩
    rw [Arrow.Stream.readBatches, env]
    simp [last, bind, Except.bind, pure, Except.pure]
  | cons g xs ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      change Window (frame g ++ records xs) input start at w
      change start + ((frame g).len + (records xs).len) = input.len at last
      have mem := sub List.mem_cons_self
      have atFrame : Window (frame g) input start := subwindow w (.left .self _)
      obtain ⟨pad, _, f, count, raw, step⟩ := Float32Schema.read_record_at b
        ((declarations g).trans decl.symm) (shape g (present g mem)) (record_bounds h g mem) atFrame aligned
      have head : decode o b f = .ok (batch g) := by
        simp only [decode, raw, observed, count, bind, Except.bind, pure, Except.pure]
        rfl
      obtain ⟨fs, run, counts, vals⟩ := ih (fun _ mem => sub (.tail _ mem)) fuel (start + (frame g).len)
        (f :: acc) (by simpa using room) pad (subwindow w (.right _ .self)) (by omega)
      refine ⟨f :: fs, ?_, ?_, ?_⟩
      · rw [step]
        simpa [List.reverse_cons, frame] using run
      · exact congrArg₂ List.cons count counts
      · simp [head, vals, bind, Except.bind, pure, Except.pure]

include present h in
public theorem native_groups :
    let input := wire gs
    ∃ b : Binding o.arrow.ipc input, Float32Schema.bindSchema o.arrow.ipc input = .ok b ∧
      b.fields = fields s ∧ b.next = 8 + Float32Schema.schemaSize (fields s) ∧
      ∃ fs, Arrow.Stream.readBatches o.arrow.ipc input (b.fields.map carrier) o.arrow.ipc.batches b.next [] =
        .ok fs ∧ fs.map (·.metadata.rowCount) = cuts gs ∧ fs.mapM (decode o b) = .ok (gs.map batch) := by
  obtain ⟨b, bound, decl, cursor⟩ :=
    Float32Schema.bind_schema h.schema (wire_extent present h).1 (.left .self _)
  have pos : b.next = (Float32Schema.header (fields s)).len := cursor.trans header_len.symm
  have aligned : b.next % 8 = 0 := by
    have := (Float32Schema.metadata_extent (fields s)).2.2.2
    omega
  exact ⟨b, bound, decl, cursor, drain present h b decl gs (by simp) _ _ [] (by simpa [cuts] using h.batches)
    aligned (by rw [pos]; exact .right _ .self) (by rw [pos]; rfl)⟩

include present h in
public theorem read_groups : read o (wire gs) = .ok (fields s, gs.map batch) := by
  obtain ⟨b, bound, decl, _, fs, run, counts, values⟩ := native_groups present h
  have cap := (wire_extent present h).2.2
  have budget : Arrow.Body.checkBudget o.arrow b.fields.length (fs.map (·.metadata.rowCount)).sum = .ok () := by
    rw [counts, decl]
    simp [fields, Arrow.Body.checkBudget, Nat.not_lt.mpr h.rows, Nat.not_lt.mpr h.cells]
  simp only [Parquet.WholeFile.Ordered.V2Float.Ipc.read, Nat.not_lt.mpr cap, ↓reduceIte, bound, run, budget, values,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [decl]

include present h in
public theorem emit_groups : emit o gs = .ok (wire gs) := by
  have ok := (preflight_iff (cuts gs)).mpr ⟨h.batches, h.rows, h.cells, h.bytes⟩
  obtain ⟨b, bound, decl, _⟩ := Float32Schema.bind_schema h.schema (Float32Schema.header_wf _) .self
  have parts := (emit_frames present h b decl gs (by simp)).1
  simp only [emit, ok, Float32Schema.emit_schema h.schema, bound, parts, Except.mapError, bind, Except.bind]
  change (do
    if (← read o (wire gs)) = (fields s, gs.map batch) then return wire gs
    else throw Failure.mismatch) = .ok _
  rw [read_groups present h]
  simp [bind, Except.bind, pure, Except.pure]

public theorem zero_record (g : Scan.Columns s Cell) (zero : g.rowCount = 0) (h : Bounds o s (cuts [g])) :
    (batch g).rows = [] ∧
      (wire [g]).len = (wire (s := s) []).len + 8 + (104 + 48 * s.width) ∧
      wire [g] ≠ wire (s := s) [] := by
  have slots : ∀ c ∈ [g], Required c := by
    intro c hc i _ v hv
    cases List.mem_singleton.mp hc
    have empty := List.length_eq_zero_iff.mp ((g.length_eq i).trans zero)
    rw [empty] at hv
    cases hv
  have len := (wire_extent slots h).2.1
  have no : (wire (s := s) []).len = 8 + Float32Schema.schemaSize (fields s) + 8 :=
    congrArg (· + 8) header_len
  simp [wireSize, cuts, zero, recordSize, Float32Schema.extent, Arrow.Writer.padding] at len
  refine ⟨by simp [batch, AlignedColumns.toRows, zero], by omega, ?_⟩
  intro eq
  rw [eq] at len
  omega

public theorem emit_checked {bytes : KBytes} (ok : emit o gs = .ok bytes) :
    read o bytes = .ok (fields s, gs.map batch) ∧
    gs.length ≤ o.arrow.ipc.batches ∧ (cuts gs).sum ≤ o.arrow.totalRows ∧
      s.width * (cuts gs).sum ≤ o.arrow.totalCells ∧ bytes.len ≤ o.maxBytes := by
  unfold emit at ok
  cases check : preflight o s (cuts gs) with
  | error e => simp [check, bind, Except.bind] at ok
  | ok v =>
    obtain ⟨count, rows, cells, _⟩ := (preflight_iff _).mp check
    simp only [check, bind, Except.bind] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i val readback
    split at ok <;> try contradiction
    rename_i exactRows
    cases Except.ok.inj ok
    refine ⟨readback.trans (congrArg Except.ok exactRows), by simpa [cuts] using count, rows, cells, ?_⟩
    unfold Parquet.WholeFile.Ordered.V2Float.Ipc.read at readback
    split at readback
    · contradiction
    · omega

variable {l : Limits} {r : Root}

public theorem convert_checked {source bytes} (ok : convert l o s source = .ok bytes) :
    ∃ (got : Schema) (groups : List (Scan.Columns got Cell)),
      readAll l s source = .ok ⟨got, ⟨groups, .eos⟩⟩ ∧
      read o bytes = .ok (fields got, groups.map batch) ∧
      groups.length ≤ o.arrow.ipc.batches ∧ (cuts groups).sum ≤ o.arrow.totalRows ∧
      got.width * (cuts groups).sum ≤ o.arrow.totalCells ∧ bytes.len ≤ o.maxBytes := by
  unfold convert at ok
  cases opened : readAll l s source with
  | error e => simp [opened] at ok
  | ok event =>
    obtain ⟨got, groups, term⟩ := event
    rw [opened] at ok
    cases term <;> try contradiction
    exact ⟨got, groups, rfl, emit_checked ok⟩

public theorem convert_file (f : File l r) (bounds : Bounds o f.schema (f.metadata.rowGroups.map (·.numRows.toNat))) :
    let bytes := wire f.groups
    let bs := f.groups.map batch
    convert l o f.schema f.bytes = .ok bytes ∧ read o bytes = .ok (fields f.schema, bs) ∧
      bs.map Batch.count = f.metadata.rowGroups.map (·.numRows.toNat) ∧
      bs.flatMap Batch.rows = f.denote.rows.map row ∧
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

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Float.Ipc
