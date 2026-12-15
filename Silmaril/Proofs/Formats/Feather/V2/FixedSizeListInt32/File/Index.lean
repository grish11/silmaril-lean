module

public import Silmaril.Formats.Feather.V2.FixedSizeListInt32.File.Defs
import all Silmaril.Formats.Feather.V2.FixedSizeListInt32.File.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.Schema
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Metadata.Schema
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.File

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.FixedSizeListInt32.File

variable {ipc : Limits} {s input : KBytes} {ix : Index}

open Temporal.Metadata in
public theorem read_footer (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix := by
  have h := w.header
  have root : fileFooterTable ipc s = .ok (view w.root) := by
    simp [fileFooterTable, h.source, Nat.not_lt.mpr h.budget, forward h.root,
      layout h.source h.layout, shape h.shape, number h.version h.layout.objectBounds.2,
      bind, Except.bind, pure, Except.pure]
  have hdr : footerField ipc s (view w.payload) = .ok ix.field := by
    simp [footerField, schemaWith, schemaFields, shape w.schema.shape,
      number w.schema.endian w.layout.objectBounds.2, elements w.schema.vector,
      Nat.min_eq_left w.schema.budget, empty w.schema.custom, empty w.schema.features,
      forward w.schema.field.link, parent h.source w.schema.field, w.signed, bind, Except.bind, pure, Except.pure]
  have entries := map_entries w.entries (fun i => readFileBlock s (w.first + 24 * i))
    (fun _ _ b => block_at b)
  simp [readFooter, fileFooterWith, root, empty w.dictionaries, empty h.custom, link w.schemaRef,
    require, layout h.source w.layout, hdr, fileRecordBlocks, elements w.vector,
    Nat.not_lt.mpr w.budget, entries, bind, Except.bind, pure, Except.pure]

public theorem index_eq {f : Silmaril.Formats.Feather.V2.FixedSizeListInt32.Field} (w : IndexLayout ipc input ix f) :
    readIndex ipc input = if f ≠ ix.field then .error .schemaMismatch else .ok ix := by
  have before : 8 ≤ w.span.start := by
    cases eq : ix.blocks with
    | nil =>
      have fits := w.fits
      rw [eq, FileReader.BlocksFit] at fits
      omega
    | cons b bs =>
      obtain ⟨addr, _, _, _, _, inside⟩ := w.fits.block_range (block := b) (by simp [eq])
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
  simp only [readIndex, span, read_footer w.footer, env, w.fits, not_true_eq_false, ↓reduceIte, marker,
    schema_eq w.message, w.signed, Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

end Silmaril.Proofs.Formats.Feather.V2.FixedSizeListInt32.File
