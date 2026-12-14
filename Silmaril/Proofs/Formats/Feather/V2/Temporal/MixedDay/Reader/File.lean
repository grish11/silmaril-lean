module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Defs
public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Defs
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Thms
import Silmaril.Formats.Feather.V2.Temporal.Reader.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.Thms
import Silmaril.Formats.Feather.V2.Temporal.Inversion.MixedDay.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Reader

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.MixedDay (Storage FileAt)
open Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader (Result bindField)
open Silmaril.Formats.Feather.V2.Temporal.Reader (bindField_sound readBlocks_sound readBlocks_complete)

private theorem bind_ok {α β ε : Type} {x : Except ε α} {k : α → Except ε β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, h⟩

private theorem unmap {α ε δ : Type} {x : Except ε α} {wrap : ε → δ} {a : α}
    (h : x.mapError wrap = .ok a) : x = .ok a := by
  cases x <;> cases h
  rfl

public theorem bindField_iff {f : SchemaReader.Field} {g : MixedFlat.Timestamp.Field} {i : Nat} :
    bindField f i = .ok g ↔ Storage f g := by
  constructor
  · intro h
    obtain ⟨name, nullable, kind⟩ := f
    cases kind with
    | primitive _ | timestamp _ _ => exact .mixed (bindField_sound h)
    | date unit =>
      cases unit with
      | millisecond => contradiction
      | day =>
        cases nullable with
        | false => contradiction
        | true => cases Except.ok.inj h; exact .day
  · intro h
    cases h with
    | day => rfl
    | mixed w =>
      cases w with
      | int32 | utf8 => rfl
      | timestamp zone => rcases zone with rfl | rfl <;> rfl

private theorem bindings {fs : List SchemaReader.Field} {gs : List MixedFlat.Timestamp.Field} {i : Nat} :
    (fs.zipIdx i).mapM (fun (f, j) => bindField f j) = .ok gs ↔ List.Forall₂ Storage fs gs := by
  constructor
  · intro h
    induction fs generalizing gs i with
    | nil => cases Except.ok.inj h; exact .nil
    | cons f fs ih =>
      rw [List.zipIdx_cons, List.mapM_cons] at h
      obtain ⟨_, first, h⟩ := bind_ok h
      obtain ⟨_, rest, h⟩ := bind_ok h
      cases Except.ok.inj h
      exact .cons (bindField_iff.mp first) (ih rest)
  · intro h
    induction h generalizing i with
    | nil => rfl
    | cons first _ ih =>
      rw [List.zipIdx_cons, List.mapM_cons, ih]
      dsimp only
      rw [bindField_iff.mpr first]
      rfl

variable {limits : ObservationLimits} {input : KBytes}

public theorem complete {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input schema storage) : MixedDay.Reader.read limits input = .ok ⟨schema, storage⟩ := by
  obtain ⟨span, footer, env, message, _, trace⟩ := MixedDay.reads w
  have eos := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.eos
  have records : List.Forall₂ (fun b t => Nonempty (RecordWire limits.ipc input storage.fields b t))
      w.blocks storage.batches := by
    refine List.Forall₂.imp ?_ w.records
    rintro _ _ ⟨r⟩
    exact ⟨⟨r.record, r.envelope, Metadata.read_record r.metadata, r.bodyLimit,
      r.metadata.budget, r.rows, r.ordered, r.assignment, r.columns⟩⟩
  have batches := readBlocks_complete trace w.fits records 0
  have fields := (bindings (i := 0)).mpr w.fields
  have little : schema.endianness = .little := w.index.schema.little
  have width : schema.fields.length ≤ limits.ipc.fields := w.index.schema.budget
  have count : w.blocks.length ≤ limits.ipc.batches := w.index.budget
  simp [MixedDay.Reader.read, span, footer, env, Nat.not_lt.mpr count, w.fits, eos, message, little,
    Nat.not_lt.mpr width, fields, batches, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem sound {result : Result} (h : MixedDay.Reader.read limits input = .ok result) :
    Nonempty (FileAt limits input result.schema result.storage) := by
  unfold MixedDay.Reader.read at h
  obtain ⟨span, spanRead, h⟩ := bind_ok h
  obtain ⟨footer, footerRead, h⟩ := bind_ok h
  obtain ⟨env, envRead, h⟩ := bind_ok h
  cases env with
  | eos => contradiction
  | metadata size =>
    dsimp only at h
    split at h <;> try contradiction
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
      obtain ⟨fields, bound, h⟩ := bind_ok h
      obtain ⟨batches, indexed, h⟩ := bind_ok h
      cases Except.ok.inj h
      cases not_not.mp same
      have fs := bindings.mp (unmap bound)
      obtain ⟨rs, r, c⟩ := readBlocks_sound span.source (Nat.zero_le _) (by simp) indexed
      obtain ⟨start, padding, stop, length, domain, _, _⟩ :=
        FileReader.readFooterSpan_verified (unmap spanRead)
      obtain ⟨index⟩ := Inversion.MixedDay.footer (not_not.mp little) fs (unmap footerRead)
      refine ⟨{
        span := span, leading := start, padding := padding, trailing := stop,
        lengthWord := length, signedLength := domain, blocks := footer.blocks, index := index,
        schemaSize := size, schemaPrefix := (readEnvelope_iff _ _ _ _ span.source).mp (unmap envRead),
        message := Inversion.MixedDay.schema_message (not_not.mp little) fs (unmap embedded),
        fields := fs, fits := not_not.mp fits,
        eos := (readEnvelope_iff _ _ _ _ span.source).mp (unmap tail),
        rowLimit := by simpa using r, cellLimit := by simpa using c, records := ?_ }⟩
      refine List.Forall₂.imp ?_ rs
      rintro _ _ ⟨w⟩
      obtain ⟨msg⟩ := Inversion.record_iff.mp w.message
      exact ⟨⟨w.record, w.envelope, msg, w.bodyLimit, w.rows, w.ordered, w.assignment, w.columns⟩⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Reader
