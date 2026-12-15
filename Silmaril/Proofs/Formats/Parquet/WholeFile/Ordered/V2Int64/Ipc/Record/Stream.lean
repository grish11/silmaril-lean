module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Read
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record.Write
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Int64 (Cell)
open Parquet.WholeFile.Ordered.V2Int64.Ipc
open Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
open Arrow.RecursiveSchema
open Binary.Stream.Writer (serializeBatch serialize emit)
open Arrow.RecursiveSchema.Stream (Completed pollWith pollRecordWith drainWith readTraceWith)
open Binary.Stream (observer)
open Arrow.StreamWriter (Window eos)

variable {s : Parquet.WholeFile.Ordered.V2Int64.Schema}
  {groups : List (Scan.Columns s Cell)} {ipc : Binary.Stream.Limits}

private def records (gs : List (Scan.Columns s Cell)) :=
  (gs.map frame).foldr (· ++ ·) eos

private theorem records_wf (slots : ∀ g ∈ groups, RequiredSlots g) (caps : Bounds ipc s groups)
    (gs : List (Scan.Columns s Cell)) (sub : gs ⊆ groups) :
    (records gs).wf = true := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have mem := sub List.mem_cons_self
    have h := (frame_record g (slots g mem) (caps.records g mem)).1
    exact KBytes.wf_append (Arrow.StreamWriter.emitFrame_exact h).1 (ih (fun _ h => sub (.tail _ h)))

private theorem subwindow {a b c : KBytes} {i k : Nat} (outer : Window b c i) (inner : Window a b k) :
    Window a c (i + k) := by
  induction outer with
  | self => simpa using inner
  | left _ back ih => exact .left ih back
  | right front _ ih => simpa only [Nat.add_assoc] using Window.right front ih

variable {input : KBytes} (wf : input.wf = true)

private theorem poll_record {start : Nat} (f : Batch.Frame ipc (schema s) input start)
    {obs : Binary.Rows.Observation} (read : Batch.readFrame ipc (schema s) input start = .ok f)
    (decoded : observer.decode f = .ok obs) (ordinal fuel : Nat) :
    pollWith observer ipc (schema s) input wf ordinal start (fuel + 1) =
      .yield (Completed.ofFrame ordinal f obs) := by
  rw [Batch.readFrame_of_envelope wf f.envelope] at read
  unfold pollWith
  split <;> rename_i env
  · rw [f.envelope] at env; contradiction
  · cases Except.ok.inj (f.envelope.symm.trans env)
  · cases Arrow.Envelope.metadata.inj (Except.ok.inj (f.envelope.symm.trans env))
    simp only [pollRecordWith, read, decoded]

/-- Drain the suffix at its actual cursor. At zero fuel the final EOS
must still be inspected, and its eight bytes must exhaust the input. -/
private theorem drain (slots : ∀ g ∈ groups, RequiredSlots g) (caps : Bounds ipc s groups)
    (gs : List (Scan.Columns s Cell)) (sub : gs ⊆ groups)
    (fuel ordinal start : Nat) (acc : List (Completed Binary.Rows.Observation)) (room : gs.length ≤ fuel)
    (aligned : start % 8 = 0) (w : Window (records gs) input start)
    (last : start + (records gs).len = input.len) :
    let result := drainWith observer ipc (schema s) input wf fuel ordinal start acc
    result.1.map Completed.observed = acc.reverse.map Completed.observed ++ gs.map batch ∧
      result.2 = .eos (ordinal + gs.length) (input.len - 8) := by
  induction gs generalizing fuel ordinal start acc with
  | nil =>
    change Window eos _ _ at w
    change start + 8 = input.len at last
    have env := w.readEnvelope_at aligned rfl (Arrow.StreamWriter.read_eos ipc.schema.ipc)
    have stop : pollWith observer ipc (schema s) input wf ordinal start fuel = .stop (.eos ordinal start) := by
      unfold pollWith
      split <;> simp_all
    cases fuel <;> simp [drainWith, stop, ← last]
  | cons g gs ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      let part := frame g
      let rest := records gs
      change Window (part ++ rest) input start at w
      change start + (part.len + rest.len) = input.len at last
      have mem := sub List.mem_cons_self
      obtain ⟨f, read, decoded, advance, next⟩ := read_record_at g (slots g mem) (caps.records g mem)
        wf aligned (subwindow w (.left .self rest))
      have step := poll_record wf f read decoded ordinal fuel
      let done := Completed.ofFrame ordinal f (batch g)
      change done.next = start + part.len at advance
      have tail := ih (fun _ h => sub (.tail _ h)) fuel (ordinal + 1) done.next (done :: acc) (by simpa using room)
        next (by rw [advance]; exact subwindow w (.right part .self)) (by rw [advance, Nat.add_assoc]; exact last)
      dsimp only
      rw [drainWith, step]
      simpa [List.reverse_cons, done, Completed.ofFrame, Nat.add_assoc, Nat.add_comm 1] using tail

public theorem read_groups (slots : ∀ g ∈ groups, RequiredSlots g) (caps : Bounds ipc s groups) :
    let bytes := wire s groups
    ∃ trace, Binary.Stream.read ipc bytes = .ok trace ∧ trace.schema = schema s ∧
      trace.schemaEnd = 8 + schemaSize s ∧ trace.batches.map Completed.observed = groups.map batch ∧
      trace.terminal = .eos groups.length (bytes.len - 8) := by
  obtain ⟨opened, len, aligned⟩ := open_schema caps.schema (records groups)
    (records_wf slots caps groups (by simp))
  change readFrameFor Binary.Kind ipc.schema (wire s groups) = _ at opened
  rw [← len] at opened
  let bytes := wire s groups
  have wf : bytes.wf = true := readFrameFor_source opened
  let result := drainWith observer ipc (schema s) bytes wf ipc.schema.ipc.batches 0 (header s).len []
  have tail := drain wf slots caps groups (by simp) _ 0 (header s).len [] caps.batches aligned
    (.right (header s) .self) rfl
  have terminal : result.2 = .eos groups.length (bytes.len - 8) := by simpa only [Nat.zero_add] using tail.2
  let trace : Binary.Stream.Trace := ⟨schema s, (header s).len, result.1, result.2⟩
  have start : readTraceWith observer ipc bytes = .ok trace := by
    unfold readTraceWith
    split
    · rename_i e bad
      rw [opened] at bad; contradiction
    · rename_i s offset success
      cases Except.ok.inj (opened.symm.trans success)
      rfl
  refine ⟨trace, ?_, rfl, len, tail.1, terminal⟩
  change Stream.readWith observer ipc bytes = _
  simp only [Stream.readWith, start, Except.mapError, bind, Except.bind, trace, terminal, pure, Except.pure]

public theorem serialize_groups (slots : ∀ g ∈ groups, RequiredSlots g) (caps : Bounds ipc s groups) :
    serialize ipc (schema s) (groups.map batch) = .ok (wire s groups) := by
  have write (gs : List (Scan.Columns s Cell)) (sub : gs ⊆ groups) (n : Nat) :
      Stream.Writer.writeRecordsWith (serializeBatch ipc (schema s)) n (gs.map batch) = .ok (gs.map frame) := by
    induction gs generalizing n with
    | nil => rfl
    | cons g gs ih =>
      have mem := sub List.mem_cons_self
      have ok := serialize_record g (slots g mem) (caps.records g mem)
      simp only [List.map_cons, Stream.Writer.writeRecordsWith, ok, ih (fun _ h => sub (.tail _ h)), Except.map]
  rw [serialize_after_schema caps.schema groups caps.batches, write groups (by simp)]
  rfl

public theorem emit_groups (slots : ∀ g ∈ groups, RequiredSlots g) (caps : Bounds ipc s groups) :
    emit ipc (schema s) (groups.map batch) = .ok (wire s groups) := by
  obtain ⟨trace, read, fields, _, cuts, _⟩ := read_groups slots caps
  have same := agrees_of_exact caps.schema.depth groups trace fields cuts
  simp only [emit, serialize_groups slots caps, read, same, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem wire_length (slots : ∀ g ∈ groups, RequiredSlots g) (caps : Bounds ipc s groups) :
    (wire s groups).len = 8 + schemaSize s +
      (groups.map fun g => 8 + metadataSize s.width + s.width * extent g.rowCount).sum + 8 := by
  have frames (gs : List (Scan.Columns s Cell)) (sub : gs ⊆ groups) :
      (records gs).len = (gs.map fun g => 8 + metadataSize s.width + s.width * extent g.rowCount).sum + 8 := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have mem := sub List.mem_cons_self
      change (frame g).len + (records gs).len = _
      rw [(frame_record g (slots g mem) (caps.records g mem)).2, ih (fun _ h => sub (.tail _ h))]
      simp [Nat.add_assoc]
  change (header s).len + (records groups).len = _
  rw [(open_schema caps.schema eos rfl).2.1, frames groups (by simp), ← Nat.add_assoc]

public theorem zero_record (g : Scan.Columns s Cell) (zero : g.rowCount = 0)
    (caps : RecordBounds ipc s.width g.rowCount) :
    (batch g).rows = [] ∧ (wire s [g]).len = (wire s []).len + 8 + metadataSize s.width ∧
      wire s [g] ≠ wire s [] := by
  have empty : (batch g).rows = [] := List.length_eq_zero_iff.mp ((batch_count g).2.trans zero)
  have slots : RequiredSlots g := by
    intro i _ x mem
    rw [List.length_eq_zero_iff.mp ((g.length_eq i).trans zero)] at mem
    contradiction
  have size := (frame_record g slots caps).2
  rw [zero, show extent 0 = 0 from rfl, Nat.mul_zero, Nat.add_zero] at size
  have len : (wire s [g]).len = (wire s []).len + 8 + metadataSize s.width := by
    change (header s).len + ((frame g).len + 8) = (header s).len + 8 + 8 + _
    omega
  exact ⟨empty, len, fun same => by rw [same] at len; omega⟩

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Record
