module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File.Reader.Defs
import all Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Reader.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.Schema
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File

open Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V2.Temporal.Duration
open Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File

variable {ipc : Limits} {s input : KBytes} {ix : Index}

open Metadata in
public theorem footer (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix := by
  have h := w.header
  have root : fileFooterTable ipc s = .ok (view w.root) := by
    simp [fileFooterTable, h.source, Nat.not_lt.mpr h.budget, forward h.root,
      layout h.source h.layout, shape h.shape, number h.version h.layout.objectBounds.2,
      bind, Except.bind, pure, Except.pure]
  have hdr : Mixed.readFields ipc s (view w.payload) = .ok ix.fields := by
    have fields := map_entries w.schema.fields
      (fun i => do Mixed.readField s (← target s (w.schema.first + 4 * i)))
      (fun _ _ f => entry h.source f)
    simp only [bind, Except.bind] at fields
    simp [Mixed.readFields, schemaWith, schemaFields, shape w.schema.shape,
      number w.schema.endian w.layout.objectBounds.2, elements w.schema.vector,
      Nat.not_lt.mpr w.schema.budget, empty w.schema.custom, empty w.schema.features,
      fields, bind, Except.bind, pure, Except.pure]
  have entries := map_entries w.entries (fun i => readFileBlock s (w.first + 24 * i))
    (fun _ _ b => block_at b)
  simp [readFooter, fileFooterWith, root, empty w.dictionaries, empty h.custom, link w.schemaRef,
    require, layout h.source w.layout, hdr, fileRecordBlocks, elements w.vector,
    Nat.not_lt.mpr w.budget, entries, bind, Except.bind, pure, Except.pure]

public theorem index_eq {fs : List Mixed.Field} (w : Layout ipc input ix fs) :
    readIndex ipc input =
      if fs ≠ ix.fields then .error .schemaMismatch
      else if ix.fields.all supportedZone then .ok ix else .error .unsupportedZone := by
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
  simp only [readIndex, span, footer w.footer, env, w.fits, not_true_eq_false, ↓reduceIte, marker,
    read_schema w.message, Except.mapError, bind, Except.bind, pure, Except.pure]
  cases ix.fields.all supportedZone <;> rfl

public theorem index (w : IndexAt ipc input ix) : readIndex ipc input = .ok ix := by
  simp [index_eq w.toLayout, w.zones]

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File
