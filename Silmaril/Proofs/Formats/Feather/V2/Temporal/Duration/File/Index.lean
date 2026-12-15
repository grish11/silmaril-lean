module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.File.Footer
import Silmaril.Formats.Feather.V2.Temporal.Duration.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Silmaril.Formats.Feather.V2.Temporal.Duration.File

variable {ipc : Limits} {input : KBytes} {ix : Index}

public theorem index_eq {f : Duration.Field} (w : Layout ipc input ix f) :
    readIndex ipc input = if f ≠ ix.field then .error .schemaMismatch else .ok ix := by
  have before : 8 ≤ w.span.start := by
    have fits := w.fits
    cases eq : ix.blocks with
    | nil => rw [eq, FileReader.BlocksFit] at fits; omega
    | cons b bs =>
      rw [eq] at fits
      obtain ⟨addr, _, _, _, _, inside, _⟩ := fits
      unfold FileBlock.endOffset at inside
      omega
  have extent := w.span.extent
  have start : input.len - 10 - w.span.length = w.span.start := by omega
  have span : FileReader.readFooterSpan ipc input = .ok w.span := by
    have positive := w.span.positive
    have cap := w.footer.header.budget
    rw [KBytes.len_slice] at cap
    simp (disch := omega) [FileReader.readFooterSpan, w.span.source, w.leading, w.padding, w.trailing,
      w.lengthWord, Nat.not_le.mpr w.signedLength, Nat.not_lt.mpr cap,
      start, w.span.aligned, ite_eq_right, dite_eq_right]
  have env := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.schemaPrefix
  have marker := (readEnvelope_iff _ _ _ _ w.span.source).mpr w.marker
  simp only [readIndex, span, footer_iff.mpr ⟨w.footer⟩, env, w.fits, not_true_eq_false, ↓reduceIte, marker,
    Duration.schema_iff.mpr w.message,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

private theorem bind_ok {α β ε : Type} {a : Except ε α} {k : α → Except ε β} {y : β}
    (h : (a >>= k) = .ok y) : ∃ x, a = .ok x ∧ k x = .ok y := by
  cases a with
  | ok x => exact ⟨x, rfl, h⟩
  | error _ => contradiction

private theorem unwrap {α ε δ : Type} {a : Except ε α} {wrap : ε → δ} {x : α}
    (h : a.mapError wrap = .ok x) : a = .ok x := by
  cases a with
  | ok _ => exact congrArg Except.ok (Except.ok.inj h)
  | error _ => contradiction

private theorem sound (h : readIndex ipc input = .ok ix) : Nonempty (IndexAt ipc input ix) := by
  obtain ⟨span, spanRead, h⟩ := bind_ok h
  obtain ⟨footer, footerRead, h⟩ := bind_ok h
  obtain ⟨env, schemaPrefix, h⟩ := bind_ok h
  cases env <;> try contradiction
  rename_i size
  dsimp only at h
  split at h <;> try contradiction
  rename_i fits
  obtain ⟨env, marker, h⟩ := bind_ok h
  cases env <;> try contradiction
  obtain ⟨f, schema, h⟩ := bind_ok h
  split at h <;> try contradiction
  rename_i same
  cases Except.ok.inj h
  rw [not_not.mp same] at schema
  obtain ⟨lead, pad, trail, word, signed, _, _⟩ := FileReader.readFooterSpan_verified (unwrap spanRead)
  obtain ⟨ft⟩ := footer_iff.mp (unwrap footerRead)
  exact ⟨⟨span, lead, pad, trail, word, signed, ft, size,
    (readEnvelope_iff _ _ _ _ span.source).mp (unwrap schemaPrefix),
    Duration.schema_iff.mp (unwrap schema), not_not.mp fits,
    (readEnvelope_iff _ _ _ _ span.source).mp (unwrap marker)⟩⟩

public theorem index_iff : readIndex ipc input = .ok ix ↔ Nonempty (IndexAt ipc input ix) :=
  ⟨sound, fun ⟨w⟩ => by simp [index_eq w]⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.File
