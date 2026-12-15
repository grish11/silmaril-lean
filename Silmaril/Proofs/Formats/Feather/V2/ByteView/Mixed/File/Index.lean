module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.File.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.ByteView.Mixed.File

variable {ipc : Limits} {s input : KBytes} {footer : MixedFlat.FileFooter}

open Temporal.Metadata in
public theorem footer_eq (w : FooterAt ipc s footer) :
    MixedFlat.readFileFooter ipc s = .ok footer := by
  have h := w.header
  have root : fileFooterTable ipc s = .ok (view w.root) := by
    simp [fileFooterTable, h.source, Nat.not_lt.mpr h.budget, forward h.root,
      layout h.source h.layout, shape h.shape, number h.version h.layout.objectBounds.2,
      bind, Except.bind, pure, Except.pure]
  have hdr := schema_at h.source w.layout.objectBounds.2 w.schema
  have entries := map_entries w.entries (fun i => readFileBlock s (w.first + 24 * i))
    (fun _ _ b => block_at b)
  simp [MixedFlat.readFileFooter, fileFooterWith, root, empty w.dictionaries, empty h.custom,
    link w.schemaRef, require, layout h.source w.layout, hdr, fileRecordBlocks,
    elements w.vector, Nat.not_lt.mpr w.budget, entries, bind, Except.bind, pure, Except.pure]

variable {span : FileReader.FooterSpan input} {size : Nat} {fs : List MixedFlat.Field}

private theorem span_eq (w : Prefix ipc span footer size fs) :
    FileReader.readFooterSpan ipc input = .ok span := by
  have extent := span.extent
  have start : input.len - 10 - span.length = span.start := by omega
  have positive := span.positive
  have before := w.before
  have cap := w.original.header.budget
  rw [KBytes.len_slice] at cap
  simp (disch := omega) [FileReader.readFooterSpan, span.source, w.leading, w.padding, w.trailing,
    w.lengthWord, Nat.not_le.mpr w.signedLength, Nat.not_lt.mpr cap,
    start, span.aligned, ite_eq_right, dite_eq_right]

public theorem mismatch (w : Prefix ipc span footer size fs) (bad : fs ≠ footer.fields) :
    MixedFlat.File.readIndex ipc input = .error .schemaMismatch := by
  have env := (readEnvelope_iff _ _ _ _ span.source).mpr w.envelope
  simp [MixedFlat.File.readIndex, span_eq w, footer_eq w.original, env, Nat.not_lt.mpr w.before,
    schema_eq w.message, bad, Except.mapError, bind, Except.bind]
  rfl

public theorem coverage_error (w : Prefix ipc span footer size footer.fields)
    (bad : ¬ FileReader.BlocksFit span.start (16 + size) footer.blocks) :
    MixedFlat.File.readIndex ipc input = .error .blockLayout := by
  have env := (readEnvelope_iff _ _ _ _ span.source).mpr w.envelope
  simp [MixedFlat.File.readIndex, span_eq w, footer_eq w.original, env, Nat.not_lt.mpr w.before,
    schema_eq w.message, bad, Except.mapError, bind, Except.bind]
  rfl

public theorem index_eq {ix : MixedFlat.File.Index input} (w : IndexAt ipc ix) :
    MixedFlat.File.readIndex ipc input = .ok ix := by
  have h := w.source
  have env := (readEnvelope_iff _ _ _ _ ix.span.source).mpr h.envelope
  have marker := (readEnvelope_iff _ _ _ _ ix.span.source).mpr w.marker
  simp [MixedFlat.File.readIndex, span_eq h, footer_eq h.original, env, Nat.not_lt.mpr h.before,
    schema_eq h.message, ix.fits, marker, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File
