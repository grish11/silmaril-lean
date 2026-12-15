module

public import Silmaril.Formats.Feather.Lattice.Lossless.Date32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32.Record
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Day.Thms
public import Silmaril.Formats.Feather.Lattice.Lossless.Ordered.Thms
import Silmaril.Formats.Arrow.DateFile.Thms
import all Silmaril.Formats.Arrow.DateFile.Defs
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32

open Silmaril.Formats Silmaril.Formats.Arrow
open Silmaril.Formats.Feather Silmaril.Formats.Feather.Lattice.Lossless
open Silmaril.Formats.Feather.Lattice.Lossless.Date32

variable {limits : ObservationLimits} {input : KBytes} {name : String} {batches : List Days}

private theorem before {start cursor : Nat} {blocks : List FileBlock}
    (h : FileReader.BlocksFit start cursor blocks) : cursor + 8 ≤ start := by
  cases blocks with
  | nil => exact h.le
  | cons b _ =>
    obtain ⟨off, _, size, _, _, bound, _⟩ := h
    unfold FileBlock.endOffset at bound
    omega

private theorem index (w : FileAt limits input name batches) :
    DateFile.readIndex limits.ipc input = .ok ⟨w.span, field name, w.blocks, w.schemaSize, w.fits⟩ := by
  have early := before w.fits
  have extent := w.span.extent
  have start : input.len - 10 - w.span.length = w.span.start := by omega
  have positive := w.span.positive
  have signed := w.signedLength
  have cap := w.footer.header.budget
  rw [KBytes.len_slice] at cap
  have span : FileReader.readFooterSpan limits.ipc input = .ok w.span := by
    simp (disch := omega) [FileReader.readFooterSpan, w.span.source, w.leading, w.padding, w.trailing,
      w.lengthWord, Nat.not_lt.mpr cap,
      start, w.span.aligned, ite_eq_right, dite_eq_right]
  have env := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.schemaPrefix
  have eos := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.eos
  simp [DateFile.readIndex, span, V2.Temporal.Metadata.Day.read_footer w.footer, env,
    Nat.not_lt.mpr early, V2.Temporal.Metadata.Day.read_schema w.schema, V2.Temporal.Metadata.Day.schema,
    DateBatch.selectDateUnit, w.fits, eos, field, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem records {start cursor : Nat} {blocks : List FileBlock}
    (h : List.Forall₂ (fun b xs => Nonempty (RecordAt limits.ipc input b xs)) blocks batches)
    (wf : input.wf = true) (inside : start ≤ input.len)
    (fits : FileReader.BlocksFit start cursor blocks) :
    blocks.mapM (DateFile.readRecord limits.ipc input (field name)) = .ok (batches.map civil) := by
  induction h generalizing cursor with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨w⟩ := head
    obtain ⟨_, aligned, size, padded, body, bound, more⟩ := fits
    rw [List.mapM_cons, read_record w name wf size (by omega) body (bound.trans inside), ih more]
    rfl

theorem reads (w : FileAt limits input name batches) : Reads w := by
  have extent := w.span.extent
  let idx : DateFile.Index input := ⟨w.span, field name, w.blocks, w.schemaSize, w.fits⟩
  have all := records (name := name) w.records w.span.source (by omega) w.fits
  exact ⟨idx, index w, rfl, rfl, rfl, rfl, all, idx.readAt_sequential all⟩

theorem unique {other : String} {more : List Days}
    (a : FileAt limits input name batches) (b : FileAt limits input other more) :
    name = other ∧ batches = more := by
  obtain ⟨idx, read, _, _, f, _, seq, _⟩ := reads a
  obtain ⟨idx', read', _, _, f', _, seq', _⟩ := reads b
  cases Except.ok.inj (read.symm.trans read')
  have names := congrArg DateStream.Field.name (f.symm.trans f')
  have dates := Except.ok.inj (seq.symm.trans seq')
  let raw (xs : DateValues.Column) := xs.map (fun d => d.bind DateInterop.Date32.ofCivil?)
  have left : raw ∘ civil = id := funext recover
  exact ⟨names, by simpa only [List.map_map, left, List.map_id] using congrArg (List.map raw) dates⟩

theorem agreement {a : KBytes} {framing : V1.LegacyFraming a} {table : V1.Table}
    {cells : List V1.Physical.Cells} {cols : List V1.Physical.PhysicalColumn}
    (v1 : V1.Physical.Wire framing table cells cols) (v2 : FileAt limits input name batches) :
    let x := Ordered.ofColumns table.numRows cols (Ordered.wire_aligned v1)
    Ordered.relation (Relational.kbytesOctets a) x ∧
      V1.Physical.readFile framing = .ok (Ordered.toColumns x) ∧ Reads v2 ∧
      (x = scan name batches ↔ table.numRows = batches.flatten.length ∧
        cols = [column name batches.flatten]) := by
  obtain ⟨rel, _, _, read, _⟩ := Ordered.of_wire v1
  exact ⟨rel, read, reads v2, Ordered.ofColumns_inj _ _⟩

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32
