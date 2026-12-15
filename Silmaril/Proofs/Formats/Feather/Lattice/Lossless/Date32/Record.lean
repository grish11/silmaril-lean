module

public import Silmaril.Formats.Feather.Lattice.Lossless.Date32.Defs
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Thms
import Silmaril.Formats.Arrow.DateValues.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.DateInterop.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32

open Silmaril.Formats Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.Lattice.Lossless.Date32

theorem recover (days : Days) :
    (civil days).map (fun x => x.bind DateInterop.Date32.ofCivil?) = days := by
  induction days with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [civil]

private theorem counts (days : Days) :
    (civil days).countP Option.isNone = days.countP Option.isNone := by
  induction days with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [civil]

private theorem slots {bitmap data : KBytes} {indices : List Nat} {days : Days} (node : FieldNode)
    (h : List.Forall₂ (Slot bitmap data) indices days) :
    List.Forall₂ (DateValues.SlotWire .day ⟨0, node, bitmap, data⟩) indices (civil days) := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨valid, word, bit, raw, rfl⟩ := head
    refine .cons ⟨valid, word, by simpa using bit, by simpa [DateValues.Unit.width] using raw, ?_⟩ ih
    cases valid
    · rfl
    · exact ⟨_, rfl, rfl⟩

variable {limits : Limits} {input : KBytes} {b : FileBlock} {days : Days}

private theorem decode (w : RecordAt limits input b days) (name : String)
    (wf : input.wf = true) (inside : b.endOffset ≤ input.len) :
    DateValues.decodeBatch limits (field name).decoder (field name).descriptor
      (record days w.bitmap w.data) (DateFile.bodySlice input b) = .ok (civil days) := by
  let body := DateFile.bodySlice input b
  have valid : body.wf = true := KBytes.wf_slice _ _ _ wf inside
  have size : body.len = b.bodyLength := KBytes.len_slice ..
  have ordered := w.ordered
  rw [← size] at ordered
  obtain ⟨⟨_, _, bitmap⟩, ⟨after, _, data⟩, _⟩ := ordered
  let node : FieldNode := ⟨days.length, days.countP Option.isNone⟩
  let v : DateValues.View := ⟨0, node, Body.sliceBuffer body w.bitmap, Body.sliceBuffer body w.data⟩
  have bv : v.validity.wf = true := KBytes.wf_slice _ _ _ valid bitmap
  have dv : v.values.wf = true := KBytes.wf_slice _ _ _ valid data
  have bl : v.validity.len = w.bitmap.length := KBytes.len_slice ..
  have dl : v.values.len = w.data.length := KBytes.len_slice ..
  have cap := w.bodyLimit
  have fits : v.validity.len + v.values.len ≤ limits.bodyBytes := by omega
  have bits : Body.BitmapExtent v.validity days.length := by simpa [Body.BitmapExtent, bl] using w.bits
  have words : 4 * days.length ≤ v.values.len := dl.symm ▸ w.words
  have rows : days.length ≤ limits.rows := w.metadata.budget
  have nulls : days.countP Option.isNone ≤ days.length := List.countP_le_length
  apply (DateValues.decodeBatch_iff ..).mpr
  refine ⟨v, ?_, ?_, slots node w.slots, counts days⟩
  · change DateValues.batchView limits _ body = _
    simp [DateValues.batchView, valid, size, Nat.not_lt.mpr cap, record, w.ordered, v, node]
  · change DateValues.check limits .day ⟨8, 0, 0, true⟩ v = _
    have desc : DateValues.Descriptor.validate ⟨8, 0, 0, true⟩ .day = .ok () := rfl
    simp [DateValues.check, desc, bv, dv, show v.start = 0 from rfl, show v.node = node from rfl,
      node, bits, DateValues.Unit.width, Nat.not_lt.mpr rows, Nat.not_lt.mpr fits,
      Nat.not_lt.mpr nulls, Nat.not_lt.mpr words, bind, Except.bind, pure, Except.pure]

theorem read_record (w : RecordAt limits input b days) (name : String)
    (wf : input.wf = true) (size : 8 ≤ b.metadataLength)
    (aligned : (b.offset + b.metadataLength) % 8 = 0)
    (padded : b.bodyLength % 8 = 0) (inside : b.endOffset ≤ input.len) :
    DateFile.readRecord limits input (field name) b = .ok (civil days) := by
  have env := (readEnvelope_iff _ _ _ _ wf).mpr w.envelope
  have msg := Feather.V2.Temporal.Inversion.record_iff.mpr ⟨w.metadata⟩
  have body := (readBody_iff limits input _ _ (DateFile.bodySlice input b)).mpr
    ⟨aligned, padded, w.bodyLimit, inside, rfl⟩
  simp [DateFile.readRecord, env, show 8 + (b.metadataLength - 8) = b.metadataLength by omega,
    msg, body, decode w name wf inside, bind, Except.bind, Except.mapError]

private theorem raw_slot {view : DateValues.View} (start : view.start = 0)
    {i : Nat} {d : Option Int32} (h : DateValues.SlotWire .day view i (d.map DateInterop.Date32.toCivil)) :
    Slot view.validity view.values i d := by
  obtain ⟨valid, word, bit, raw, eq⟩ := h
  refine ⟨valid, word, by simpa [start] using bit, by simpa [start, DateValues.Unit.width] using raw, ?_⟩
  cases valid
  · simpa using eq
  · obtain ⟨_, val, eq⟩ := eq
    cases Option.some.inj val
    cases d with
    | none => contradiction
    | some x =>
      have same := congrArg DateInterop.Date32.ofCivil? (Option.some.inj eq)
      simpa using same

private theorem extent {v : DateValues.View}
    (chk : DateValues.check limits .day ⟨8, 0, 0, true⟩ v = .ok ()) :
    Body.BitmapExtent v.validity (v.start + v.node.length) ∧
      4 * (v.start + v.node.length) ≤ v.values.len := by
  have desc : DateValues.Descriptor.validate ⟨8, 0, 0, true⟩ .day = .ok () := rfl
  simp only [DateValues.check, desc, bind, Except.bind, DateValues.Unit.width] at chk
  -- Discard errors before the bitmap and final word-extent checks.
  repeat' (split at chk <;> try contradiction)
  refine ⟨not_not.mp (by assumption), ?_⟩
  by_contra! short
  simp [short] at chk

private theorem wire_of_decode {rec : RecordBatch} {name : String}
    (env : EnvelopeWire limits input.toList b.offset (.metadata (b.metadataLength - 8)))
    (metadata : Feather.V2.Temporal.Metadata.BatchAt limits (DateFile.metadataSlice input b) rec b.bodyLength)
    (cap : b.bodyLength ≤ limits.bodyBytes)
    (h : DateValues.decodeBatch limits (field name).decoder (field name).descriptor
      rec (DateFile.bodySlice input b) = .ok (civil days)) :
    Nonempty (RecordAt limits input b days) := by
  obtain ⟨v, arr, chk, wire⟩ := (DateValues.decodeBatch_iff ..).mp h
  obtain ⟨node, bitmap, data, ns, bs, rows, fits, vEq⟩ := DateValues.batchView_layout arr
  obtain ⟨len, nulls⟩ := wire.counts
  have leq : days.length = node.length := by simpa [civil, vEq] using len
  have neq : days.countP Option.isNone = node.nullCount := by simpa [counts, vEq] using nulls
  have matchRec : rec = record days bitmap data := by
    cases rec; cases node
    dsimp only at ns bs rows leq neq
    simp only [record, ns, bs, ← rows, ← leq, ← neq]
  have physical := extent chk
  simp only [Body.BitmapExtent, vEq, Nat.zero_add, Body.sliceBuffer, KBytes.len_slice, ← leq] at physical
  have sl : List.Forall₂ (Slot v.validity v.values) (List.range days.length) days := by
    refine List.forall₂_iff_get.mpr ⟨by simp, fun i hi hd => ?_⟩
    have atRow := wire.slot ⟨i, by simpa [civil] using hd⟩
    apply raw_slot (by simp [vEq])
    simpa [civil, field, DateStream.Field.decoder, DateBatch.dateDecoder] using atRow
  rw [vEq] at sl
  rw [DateFile.bodySlice, KBytes.len_slice] at fits
  exact ⟨⟨bitmap, data, env, matchRec ▸ metadata, cap, fits, physical.1, physical.2, sl⟩⟩

theorem of_record {name : String} (wf : input.wf = true)
    (h : DateFile.readRecord limits input (field name) b = .ok (civil days)) :
    Nonempty (RecordAt limits input b days) := by
  unfold DateFile.readRecord at h
  cases env : readEnvelope limits input b.offset <;> simp only [env, Except.mapError, bind, Except.bind] at h
  · contradiction
  rename_i frame
  cases frame <;> try contradiction
  rename_i size
  dsimp only at h
  split at h <;> try contradiction
  have extent : size = b.metadataLength - 8 := by omega
  rw [extent] at env
  cases msg : readMessage limits (DateFile.metadataSlice input b) <;> simp only [msg] at h
  · contradiction
  rename_i message
  obtain ⟨kind, length⟩ := message
  cases kind <;> try contradiction
  rename_i rec
  dsimp only at h
  split at h <;> try contradiction
  have eq : length = b.bodyLength := by omega
  subst length
  obtain ⟨metadata⟩ := Feather.V2.Temporal.Inversion.record_iff.mp msg
  cases read : readBody limits input (b.offset + b.metadataLength) b.bodyLength <;> simp only [read] at h
  · contradiction
  obtain ⟨_, _, cap, _, rfl⟩ := (readBody_iff ..).mp read
  apply wire_of_decode (name := name) ((readEnvelope_iff _ _ _ _ wf).mp env) metadata cap
  unfold DateFile.bodySlice
  split at h
  · contradiction
  · cases Except.ok.inj h
    assumption

end Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32
