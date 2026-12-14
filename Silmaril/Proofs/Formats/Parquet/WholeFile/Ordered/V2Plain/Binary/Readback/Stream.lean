module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Frame
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Thms
import Silmaril.Formats.Arrow.MetadataWriter.BinarySchema.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Plain.Binary (RequiredSlots batch schema field)
open Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
open Arrow.RecursiveSchema
open Arrow.RecursiveSchema.Writer.Wire (metadataWith fieldSize fieldPrefixSize)
open Arrow.RecursiveSchema.Stream (Completed pollWith pollRecordWith drainWith readTraceWith)
open Binary.Stream (observer)
open Arrow.StreamWriter (Window eos)

variable {s : Scan.Schema String Parquet.WholeFile.Kind} (q : Scan.Projection s)
  {groups : List (Scan.Columns s Parquet.WholeFile.Value)} {ipc : Binary.Stream.Limits}

private def records (gs : List (Scan.Columns s Parquet.WholeFile.Value)) :=
  (gs.map fun g => frame g.rowCount (columns q g)).foldr (· ++ ·) eos

private theorem records_wf (slots : ∀ g ∈ groups, RequiredSlots q g) (caps : Bounds ipc q groups)
    (gs : List (Scan.Columns s Parquet.WholeFile.Value)) (sub : gs ⊆ groups) :
    (records q gs).wf = true := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have mem := sub List.mem_cons_self
    have h := (frame_group q g (slots g mem) (caps.records g mem)).1
    exact KBytes.wf_append (Arrow.StreamWriter.emitFrame_exact h).1 (ih (fun _ h => sub (.tail _ h)))

public theorem open_groups (slots : ∀ g ∈ groups, RequiredSlots q g) (caps : Bounds ipc q groups) :
    readFrameFor Binary.Kind ipc.schema (wire q groups) = .ok (schema q, 8 + schemaSize q) ∧
      (header q).len = 8 + schemaSize q ∧ (header q).len % 8 = 0 := by
  have width : (schema q).fields.length = q.width := List.length_ofFn
  have size : Writer.Wire.metadataSize (schema q) = schemaSize q := by
    have one (f : String × Parquet.WholeFile.Kind) : fieldSize (field f) = fieldPrefixSize f.1 0 := by
      obtain ⟨_, k⟩ := f
      cases k <;> simp [field, fieldSize]
    simp [Writer.Wire.metadataSize, schemaSize, schema, one, Function.comp_def]
  obtain ⟨ok, len, pos, aligned, read⟩ := Arrow.MetadataWriter.readSchema_binary ipc.schema (schema q)
    (by
      intro f mem
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
      obtain ⟨name, k⟩ := s.kind (q.index j)
      cases k
      · exact ⟨name, _, .inl rfl⟩
      · exact ⟨name, _, .inr rfl⟩)
    (width ▸ caps.fields) (fun h => caps.depth (width ▸ List.length_pos_iff.mpr h))
    (size ▸ caps.signedMetadata) (size ▸ caps.metadata)
  rw [size] at len
  rw [len] at pos aligned read
  have total : (header q).len = 8 + schemaSize q := congrArg (8 + ·) len
  have hw : (header q).wf = true := KBytes.wf_append rfl ok
  have wf : (wire q groups).wf = true := KBytes.wf_append hw (records_wf q slots caps _ (by simp))
  have w : Window (header q) (wire q groups) 0 := .left .self _
  have env := w.readEnvelope_at rfl hw (Arrow.StreamWriter.readEnvelope_of_metadata
    pos caps.signedMetadata aligned caps.metadata len.ge)
  have part := w.slice 8 (schemaSize q) (by omega)
  change (wire q groups).slice 8 _ = (header q).slice 8 _ at part
  rw [header, Arrow.StreamWriter.metadataPrefixWindow pos] at part
  refine ⟨?_, total, by omega⟩
  simp [readFrameFor, wf, env, part, read, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem subwindow {a b c : KBytes} {i k : Nat} (outer : Window b c i) (inner : Window a b k) :
    Window a c (i + k) := by
  induction outer with
  | self => simpa using inner
  | left _ back ih => exact .left ih back
  | right front _ ih => simpa only [Nat.add_assoc] using Window.right front ih

variable {input : KBytes} (wf : input.wf = true)

private theorem poll_record {start : Nat} (f : Batch.Frame ipc (schema q) input start)
    {obs : Binary.Rows.Observation} (read : Batch.readFrame ipc (schema q) input start = .ok f)
    (decoded : observer.decode f = .ok obs) (ordinal fuel : Nat) :
    pollWith observer ipc (schema q) input wf ordinal start (fuel + 1) =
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
private theorem drain (slots : ∀ g ∈ groups, RequiredSlots q g) (caps : Bounds ipc q groups)
    (gs : List (Scan.Columns s Parquet.WholeFile.Value)) (sub : gs ⊆ groups)
    (fuel ordinal start : Nat) (acc : List (Completed Binary.Rows.Observation)) (room : gs.length ≤ fuel)
    (aligned : start % 8 = 0) (w : Window (records q gs) input start)
    (last : start + (records q gs).len = input.len) :
    let result := drainWith observer ipc (schema q) input wf fuel ordinal start acc
    result.1.map Completed.observed = acc.reverse.map Completed.observed ++ gs.map (batch q) ∧
      result.2 = .eos (ordinal + gs.length) (input.len - 8) := by
  induction gs generalizing fuel ordinal start acc with
  | nil =>
    change Window eos _ _ at w
    change start + 8 = input.len at last
    have env := w.readEnvelope_at aligned rfl (Arrow.StreamWriter.read_eos ipc.schema.ipc)
    have stop : pollWith observer ipc (schema q) input wf ordinal start fuel = .stop (.eos ordinal start) := by
      unfold pollWith
      split <;> simp_all
    cases fuel <;> simp [drainWith, stop, ← last]
  | cons g gs ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      let part := frame g.rowCount (columns q g)
      let rest := records q gs
      change Window (part ++ rest) input start at w
      change start + (part.len + rest.len) = input.len at last
      have mem := sub List.mem_cons_self
      obtain ⟨f, read, decoded, advance, next⟩ := read_record_at q g (slots g mem) (caps.records g mem)
        wf aligned (subwindow w (.left .self rest))
      have step := poll_record q wf f read decoded ordinal fuel
      let done := Completed.ofFrame ordinal f (batch q g)
      change done.next = start + part.len at advance
      have tail := ih (fun _ h => sub (.tail _ h)) fuel (ordinal + 1) done.next (done :: acc) (by simpa using room)
        next (by rw [advance]; exact subwindow w (.right part .self)) (by rw [advance, Nat.add_assoc]; exact last)
      dsimp only
      rw [drainWith, step]
      simpa [List.reverse_cons, done, Completed.ofFrame, Nat.add_assoc, Nat.add_comm 1] using tail

public theorem read_groups (slots : ∀ g ∈ groups, RequiredSlots q g) (caps : Bounds ipc q groups) :
    let bytes := wire q groups
    ∃ trace, Binary.Stream.read ipc bytes = .ok trace ∧ trace.schema = schema q ∧
      trace.schemaEnd = 8 + schemaSize q ∧ trace.batches.map Completed.observed = groups.map (batch q) ∧
      trace.terminal = .eos groups.length (bytes.len - 8) := by
  obtain ⟨opened, len, aligned⟩ := open_groups q slots caps
  rw [← len] at opened
  let bytes := wire q groups
  have wf := readFrameFor_source opened
  let result := drainWith observer ipc (schema q) bytes wf ipc.schema.ipc.batches 0 (header q).len []
  have tail := drain q wf slots caps groups (by simp) _ 0 (header q).len [] caps.batches aligned
    (.right (header q) .self) rfl
  have terminal : result.2 = .eos groups.length (bytes.len - 8) := by simpa only [Nat.zero_add] using tail.2
  let trace : Binary.Stream.Trace := ⟨schema q, (header q).len, result.1, result.2⟩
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

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback
