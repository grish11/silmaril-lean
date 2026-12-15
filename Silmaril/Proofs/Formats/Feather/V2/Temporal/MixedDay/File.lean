module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs
import Silmaril.Formats.Feather.V2.Temporal.Metadata.MixedDay.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Column
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Readback
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.Temporal Silmaril.Formats.Feather.V2.Temporal.MixedDay

variable {limits : ObservationLimits} {input : KBytes}
  {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}

public theorem reads (w : FileAt limits input schema storage) :
    FileReader.readFooterSpan limits.ipc input = .ok w.span ∧
    SchemaReader.readFileFooter limits.ipc (input.slice w.span.start w.span.length) = .ok ⟨schema, w.blocks⟩ ∧
    readEnvelope limits.ipc input 8 = .ok (.metadata w.schemaSize) ∧
    SchemaReader.readMessage limits.ipc (input.slice 16 w.schemaSize) = .ok schema ∧
    w.blocks.length = storage.batches.length ∧
    Reads limits input storage.fields w.span.start 0 (16 + w.schemaSize) w.blocks storage.batches := by
  have before := schema_before w.fits
  have extent := w.span.extent
  have start : input.len - 10 - w.span.length = w.span.start := by omega
  refine ⟨?_, Metadata.MixedDay.read_footer w.index,
    (readEnvelope_iff _ _ _ _ w.span.source).mpr w.schemaPrefix,
    Metadata.MixedDay.read_schema w.message, w.records.length_eq, ?_⟩
  · have positive := w.span.positive
    have cap := w.index.header.budget
    rw [KBytes.len_slice] at cap
    simp (disch := omega) [FileReader.readFooterSpan, w.span.source, w.leading, w.padding, w.trailing,
      w.lengthWord, Nat.not_le.mpr w.signedLength, Nat.not_lt.mpr cap,
      start, w.span.aligned, ite_eq_right, dite_eq_right]
  · have width : storage.fields.length ≤ limits.ipc.fields := w.fields.length_eq ▸ w.index.schema.budget
    have records : List.Forall₂ (fun b t => Nonempty (RecordWire limits.ipc input storage.fields b t))
        w.blocks storage.batches := by
      refine List.Forall₂.imp ?_ w.records
      rintro _ _ ⟨r⟩
      exact ⟨⟨r.record, r.envelope, Metadata.read_record r.metadata, r.bodyLimit,
        r.metadata.budget, r.rows, r.ordered, r.assignment, r.columns⟩⟩
    apply read_records records w.span.source width w.fits (by omega)
      ((readEnvelope_iff _ _ _ _ w.span.source).mpr w.eos)
    · simpa using w.rowLimit
    · simpa using w.cellLimit

public theorem batch (w : FileAt limits input schema storage) (j : Nat) (hj : j < storage.batches.length) :
    let b := w.blocks[j]'(w.records.length_eq.symm ▸ hj)
    let t := storage.batches[j]
    List.Forall₂ (ColumnShape t.rowCount) storage.fields t.columns ∧
      ∃ r : Metadata.RecordAt limits.ipc input storage.fields b t,
        ∀ i name, schema.fields[i]? = some ⟨name, true, .date .day⟩ →
          DayRead limits.ipc (input.slice (b.offset + b.metadataLength) b.bodyLength)
            r.assignment.groups t.columns i := by
  have hi := w.records.length_eq.symm ▸ hj
  obtain ⟨r⟩ := w.records.get hi hj
  have shape := columns_shape r.columns
  rw [← r.rows] at shape
  refine ⟨shape, r, fun i name pos => ?_⟩
  let b := w.blocks[j]
  have inside : b.endOffset ≤ input.len :=
    (w.fits.block_range (List.get_mem w.blocks ⟨j, hi⟩)).2.2.2.2.2.trans (by have := w.span.extent; omega)
  apply day_at (KBytes.wf_slice _ _ _ w.span.source inside) _ r.metadata.budget w.fields _ r.columns pos
  · rw [KBytes.len_slice]
    exact r.bodyLimit
  · rw [KBytes.len_slice, r.assignment.buffersExact]
    exact r.ordered

private theorem binding_unique {fs : List SchemaReader.Field} {xs ys : List MixedFlat.Timestamp.Field}
    (h : List.Forall₂ Storage fs xs) (k : List.Forall₂ Storage fs ys) : xs = ys := by
  induction h generalizing ys with
  | nil => cases k; rfl
  | cons a _ ih =>
    cases k with
    | cons b more =>
      rw [ih more]
      cases a <;> cases b
      · rename_i p q
        cases p <;> cases q <;> rfl
      · rename_i p; cases p
      · rename_i q; cases q
      · rfl

public theorem unique {other : SchemaReader.Schema} {more : MixedFlat.Timestamp.Stream}
    (a : FileAt limits input schema storage) (b : FileAt limits input other more) :
    schema = other ∧ storage = more := by
  obtain ⟨sa, fa, pa, _, _, ra⟩ := reads a
  obtain ⟨sb, fb, pb, _, _, rb⟩ := reads b
  have span := Except.ok.inj (sa.symm.trans sb)
  have size := Envelope.metadata.inj (Except.ok.inj (pa.symm.trans pb))
  rw [span] at fa
  obtain ⟨rfl, blocks⟩ := SchemaReader.FileFooter.mk.inj (Except.ok.inj (fa.symm.trans fb))
  have fields := binding_unique a.fields b.fields
  rw [span, size, blocks, fields] at ra
  have batches := reads_unique ra rb
  cases storage; cases more; cases fields; cases batches
  exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay
