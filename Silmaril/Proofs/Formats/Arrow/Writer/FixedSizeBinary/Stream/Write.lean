module

public import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream.Defs
import Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Record.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream

open Silmaril.Formats
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary hiding emit Admitted
open Silmaril.Formats.Arrow.Writer.FixedSizeBinary.Stream
open Silmaril.Formats.Arrow.MetadataWriter.FixedSizeBinarySchema
open Silmaril.Formats.Arrow.StreamWriter (Window eos)

variable {l : Limits} {fs : List Declaration} {xs : List Batch}

private theorem emit_frames (h : ∀ b ∈ xs, b.Admitted l.arrow.ipc fs) :
    xs.mapM (fun b => Record.emitRecord l.arrow.ipc fs b.rows b.columns) = .ok (xs.map Batch.frame) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    obtain ⟨names, shape, caps⟩ := h b (by simp)
    have one : Record.emitRecord l.arrow.ipc fs b.rows b.columns = .ok b.frame :=
      Record.emit_record_iff.mpr ⟨names, shape, caps, rfl⟩
    simp only [List.mapM_cons, one, ih (fun d hd => h d (.tail _ hd)), bind, Except.bind, List.map_cons]
    rfl

private theorem emit_admitted (h : Admitted l fs xs) : emit l fs xs = .ok (wire fs xs) := by
  have count : xs.length ≤ l.arrow.ipc.batches := by simpa using h.totals.batches
  simp only [Stream.emit, Nat.not_lt.mpr h.totals.bytes, Nat.not_lt.mpr count, Arrow.Body.checkBudget,
    Nat.not_lt.mpr h.totals.rows, Nat.not_lt.mpr h.totals.cells, ↓reduceIte,
    emit_schema h.schema, emit_frames h.records, bind, Except.bind, pure, Except.pure, Except.mapError]
  rfl

private theorem admitted_frames {parts : List KBytes}
    (ok : xs.mapM (fun b => Record.emitRecord l.arrow.ipc fs b.rows b.columns) = .ok parts) :
    ∀ b ∈ xs, b.Admitted l.arrow.ipc fs := by
  induction xs generalizing parts with
  | nil => simp
  | cons c xs ih =>
    rw [List.mapM_cons] at ok
    cases first : Record.emitRecord l.arrow.ipc fs c.rows c.columns with
    | error => simp [first, bind, Except.bind] at ok
    | ok bytes =>
      cases tail : xs.mapM (fun b => Record.emitRecord l.arrow.ipc fs b.rows b.columns) with
      | error => simp [first, tail, bind, Except.bind] at ok
      | ok more =>
        obtain ⟨fields, shape, caps, _⟩ := Record.emit_record_iff.mp first
        have h : c.Admitted l.arrow.ipc fs := ⟨fields, shape, caps⟩
        simpa using And.intro h (ih tail)

public theorem emit_iff {bytes : KBytes} :
    emit l fs xs = .ok bytes ↔ Admitted l fs xs ∧ bytes = wire fs xs := by
  constructor
  · intro ok
    have gates := ok
    unfold Stream.emit at gates
    split at gates <;> try contradiction
    rename_i size
    by_cases count : xs.length > l.arrow.ipc.batches
    · simp [count, bind, Except.bind, Except.mapError] at gates
    simp only [count, ↓reduceIte, bind, Except.bind, Except.mapError] at gates
    cases budget : Arrow.Body.checkBudget l.arrow fs.length (xs.map Batch.rows).sum with
    | error => simp [budget] at gates
    | ok u =>
      cases decl : emitSchema l.arrow.ipc fs with
      | error => simp [budget, decl] at gates
      | ok head =>
        cases parts : xs.mapM (fun b => Record.emitRecord l.arrow.ipc fs b.rows b.columns) with
        | error => simp [budget, decl, parts] at gates
        | ok frames =>
          unfold Arrow.Body.checkBudget at budget
          split at budget <;> try contradiction
          split at budget <;> try contradiction
          have h : Admitted l fs xs := ⟨(emit_schema_iff.mp decl).1, admitted_frames parts,
            ⟨by simp; omega, by omega, by omega, by omega⟩⟩
          exact ⟨h, Except.ok.inj (ok.symm.trans (emit_admitted h))⟩
  · rintro ⟨h, rfl⟩
    exact emit_admitted h

private theorem header_len (fs : List Declaration) : (header fs).len = schemaEnd fs :=
  congrArg (8 + ·) (metadata_extent fs).2.1

private theorem frame_properties {b : Batch} (h : b.Admitted l.arrow.ipc fs) :
    b.frame.wf = true ∧ b.frame.len = b.size ∧ b.frame.len % 8 = 0 :=
  Record.canonical_extent h.2.1 h.2.2

public theorem extent (h : Admitted l fs xs) :
    (wire fs xs).wf = true ∧ (wire fs xs).len = byteCount fs xs ∧ (wire fs xs).len ≤ l.maxBytes := by
  have parts (ys : List Batch) (ok : ∀ b ∈ ys, b.Admitted l.arrow.ipc fs) :
      (records ys).wf = true ∧ (records ys).len = (ys.map Batch.size).sum + 8 := by
    induction ys with
    | nil => exact ⟨rfl, rfl⟩
    | cons b ys ih =>
      obtain ⟨wf, len, _⟩ := frame_properties (ok b (by simp))
      obtain ⟨valid, size⟩ := ih (fun c mem => ok c (.tail _ mem))
      refine ⟨KBytes.wf_append wf valid, ?_⟩
      change b.frame.len + (records ys).len = b.size + (ys.map Batch.size).sum + 8
      rw [len, size, Nat.add_assoc]
  obtain ⟨wf, size⟩ := parts xs h.records
  have len : (wire fs xs).len = byteCount fs xs := by
    change (header fs).len + (records xs).len = _
    rw [header_len, size, byteCount, Nat.add_assoc]
  exact ⟨KBytes.wf_append (header_wf _) wf, len, len ▸ h.totals.bytes⟩

public theorem zero_rows (h : Admitted l fs xs) (zero : ∀ b ∈ xs, b.rows = 0) :
    (wire fs xs).len = schemaEnd fs + xs.length * (8 + Record.metadataSize fs.length) + 8 := by
  have one (b : Batch) (mem : b ∈ xs) : b.size = 8 + Record.metadataSize fs.length := by
    have count := congrArg List.length (h.records b mem).1
    simp only [List.length_map] at count
    simp [Batch.size, zero b mem, count, Record.bodyExtent, bodySize, Arrow.Writer.padding, List.map_const']
  rw [(extent h).2.1, byteCount, List.map_congr_left one]
  simp [List.map_const']

private theorem inside {a b c : KBytes} {i k : Nat} (outer : Window b c i) (inner : Window a b k) :
    Window a c (i + k) := by
  induction outer with
  | self => simpa using inner
  | left _ back ih => exact .left ih back
  | right front _ ih => simpa only [Nat.add_assoc] using Window.right front ih

private theorem frames {input : KBytes} {pos : Nat} (window : Window (records xs) input pos)
    (ok : ∀ b ∈ xs, b.Admitted l.arrow.ipc fs) :
    let stop := pos + (xs.map Batch.size).sum
    Chain l.arrow.ipc input fs pos (positions pos xs) stop ∧ Window eos input stop := by
  induction xs generalizing pos with
  | nil => exact ⟨.nil pos, window⟩
  | cons b xs ih =>
    change Window (b.frame ++ records xs) input pos at window
    have h := ok b (by simp)
    have len := (frame_properties h).2.1
    have head := inside window (.left .self (records xs))
    have tail := inside window (.right b.frame .self)
    simp only [Nat.add_zero] at head tail
    obtain ⟨more, marker⟩ := ih tail (fun c hc => ok c (.tail _ hc))
    obtain ⟨valid, size, body, _⟩ := Record.packed_record h.2.1
    have chain := Chain.cons h.1 valid body (size.symm ▸ h.2.2) head more
    change Chain _ _ _ _ (⟨b.rows, b.columns, pos + b.frame.len⟩ :: _) _ at chain
    rw [len] at chain marker
    simpa only [positions, List.map_cons, List.sum_cons, Nat.add_assoc] using And.intro chain marker

public theorem observations (fs : List Declaration) (xs : List Batch) :
    (expected fs xs).batches = xs ∧ (expected fs xs).records.map Record.Result.rows = xs.map Batch.rows := by
  have go (pos : Nat) :
      ((positions pos xs).map fun b => Batch.mk b.rows b.columns) = xs ∧
        (positions pos xs).map Record.Result.rows = xs.map Batch.rows := by
    induction xs generalizing pos with
    | nil => exact ⟨rfl, rfl⟩
    | cons b xs ih => simp [positions, (ih (pos + b.size)).1, (ih (pos + b.size)).2]
  exact go _

public theorem original (h : Admitted l fs xs) :
    let input := wire fs xs
    let t := expected fs xs
    Prefix l input t ∧ Window eos input t.eosOffset ∧ t.eosOffset + 8 = input.len := by
  obtain ⟨wf, size, _⟩ := extent h
  have tail : Window (records xs) (wire fs xs) (schemaEnd fs) := by
    rw [← header_len]
    exact .right (header fs) .self
  obtain ⟨chain, marker⟩ := frames tail h.records
  refine ⟨⟨wf, h.schema, .left .self _, rfl, chain, ?_⟩, marker, size.symm⟩
  rw [(observations fs xs).2, size]
  exact h.totals

end Silmaril.Proofs.Formats.Arrow.Writer.FixedSizeBinary.Stream
