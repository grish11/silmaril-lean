module

public import Silmaril.Formats.Feather.V2.ByteView.Mixed.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File.Index
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File.Block
import Silmaril.Proofs.Formats.Feather.V2.ByteView.Mixed.File.Traversal

/-! Readback by the existing uncompressed mixed Arrow file readers.
Payload converses require independent framing of every visited record.
No arbitrary schema or footer parser inversion is assumed. -/

public section

namespace Silmaril.Formats.Feather.V2.ByteView.Mixed.File

open Arrow
open MixedFlat.File.Events (Batch schema Trace Agrees)

variable {ipc : Limits} {s input : KBytes} {footer : MixedFlat.FileFooter}
  {span : FileReader.FooterSpan input} {size : Nat} {fs : List MixedFlat.Field}

/-- Recover the ordered fields and block vector from the original footer. -/
theorem footer_eq (w : FooterAt ipc s footer) :
    MixedFlat.readFileFooter ipc s = .ok footer :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.footer_eq w

/-- One differing positional field invalidates the index, even with no records. -/
theorem mismatch (w : Prefix ipc span footer size fs) (bad : fs ≠ footer.fields) :
    MixedFlat.File.readIndex ipc input = .error .schemaMismatch :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.mismatch w bad

/-- After schema agreement, reject a gap, overlap or invalid padded extent. -/
theorem coverage_error (w : Prefix ipc span footer size footer.fields)
    (bad : ¬ FileReader.BlocksFit span.start (16 + size) footer.blocks) :
    MixedFlat.File.readIndex ipc input = .error .blockLayout :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.coverage_error w bad

/-- The leading schema, footer, coverage and pre-footer marker determine the index. -/
theorem index_eq {ix : MixedFlat.File.Index input} (w : IndexAt ipc ix) :
    MixedFlat.File.readIndex ipc input = .ok ix :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.index_eq w

variable {limits : MixedFlat.Limits} {b : FileBlock} {out : MixedFlat.Observed}

/-- Bind the original padded slices independently of payload admission. -/
theorem slices (size : 8 ≤ b.metadataLength) (w : Frame limits input fs b) :
    (MixedFlat.File.metadataSlice input b).toList =
        (input.toList.drop (b.offset + 8)).take (b.metadataLength - 8) ∧
    (range b).bodySlice input = MixedFlat.File.bodySlice input b ∧
    (MixedFlat.File.bodySlice input b).toList =
        (input.toList.drop (b.offset + b.metadataLength)).take b.bodyLength ∧
    w.record.bodyLength = b.bodyLength :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.slices size w

/-- Bind the block to its original Message and padded body, including on column errors. -/
theorem block_read (size : 8 ≤ b.metadataLength) (w : Frame limits input fs b) :
    MixedFlat.File.readRecord limits input fs b =
      (MixedFlat.readParsed limits fs w.record ((range b).bodySlice input)).mapError .decode :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.block_read size w

/-- Independent schema, frame and positional slot evidence suffice. -/
theorem block_eq (sch : SchemaBytes limits.observation.ipc s fs)
    (h : BlockAt limits input fs b out) : MixedFlat.File.readRecord limits input fs b = .ok out :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.block_eq sch h

/-- For this specific frame, the observation uses exactly its original groups.
Their Assignment recovers all fields, nodes, counts and descriptors in order.
Plan.ordered_disjoint and Plan.buffer_exact apply across field boundaries. -/
theorem storage (sch : SchemaBytes limits.observation.ipc s fs)
    (size : 8 ≤ b.metadataLength) (w : Frame limits input fs b) :
    MixedFlat.File.readRecord limits input fs b = .ok out ↔
      Within limits.observation fs.length w.record.batch.rowCount ∧
      out.rowCount = w.record.batch.rowCount ∧
      ColumnsAt limits.view ((range b).bodySlice input) w.plan.assignment.groups out.columns :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.storage sch size w

/-- Lift a metadata refusal such as Mixed.entry_error before visiting the body. -/
theorem metadata_error (source : input.wf = true) (size : 8 ≤ b.metadataLength)
    (env : EnvelopeWire limits.observation.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    {e : MixedFlat.MetadataError}
    (bad : MixedFlat.readMetadata limits.observation.ipc limits.view.dataBuffers limits.totalDataBuffers
      fs (MixedFlat.File.metadataSlice input b) = .error e) :
    MixedFlat.File.readRecord limits input fs b = .error (.metadata e) :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.metadata_error source size env bad

/-- The converse fixes the independently framed block and schema. -/
theorem block_iff (sch : SchemaBytes limits.observation.ipc s fs)
    (fr : Framed limits input fs b) :
    MixedFlat.File.readRecord limits input fs b = .ok out ↔ BlockAt limits input fs b out :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.block_iff sch fr

variable {ix : MixedFlat.File.Index input} {i : Nat}

/-- Validate the global index and read only the selected record with fresh limits. -/
theorem indexed (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[i]? = some b) (h : BlockAt limits input ix.footer.fields b out) :
    MixedFlat.File.readIndex limits.observation.ipc input = .ok ix ∧
    ix.readAt limits i = .ok (some out) :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.indexed w pos h

/-- Only the selected frame is needed to reverse indexed readback. -/
theorem indexed_iff (w : IndexAt limits.observation.ipc ix)
    (pos : ix.footer.blocks[i]? = some b) (fr : Framed limits input ix.footer.fields b) :
    ix.readAt limits i = .ok (some out) ↔ BlockAt limits input ix.footer.fields b out :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.indexed_iff w pos fr

/-- An absent ordinal requires no record evidence. -/
theorem absent_iff (w : IndexAt limits.observation.ipc ix) :
    (MixedFlat.File.readIndex limits.observation.ipc input >>= fun j => j.readAt limits i) = .ok none ↔
      ix.footer.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.absent_iff w

variable {bs tail : List FileBlock} {rs : List MixedFlat.Observed}

/-- Visit all original blocks under fresh limits. Every indexed result agrees. -/
theorem native (w : IndexAt limits.observation.ipc ix)
    (h : Native limits ix rs) :
    ix.footer.blocks.mapM (MixedFlat.File.readRecord limits input ix.footer.fields) = .ok rs ∧
    ∀ i, ix.readAt limits i = .ok rs[i]? :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.native w h

/-- The native traversal converse fixes all original frames. -/
theorem native_iff (w : IndexAt limits.observation.ipc ix)
    (fr : ∀ b ∈ ix.footer.blocks, Framed limits input ix.footer.fields b) :
    ix.footer.blocks.mapM (MixedFlat.File.readRecord limits input ix.footer.fields) = .ok rs ↔
      Native limits ix rs :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.native_iff w fr

/-- With cumulative rows and cells in bounds, the eager reader emits each
original observation in order and reaches EOS. The byte caps apply per view
column and the total variadic buffer cap applies per record. -/
theorem whole (w : IndexAt limits.observation.ipc ix)
    (h : Ordered limits ix rs) :
    ∃ es, MixedFlat.File.Events.read limits input = .ok ⟨schema ix.footer.fields, ⟨es, .eos⟩⟩ ∧
      List.Forall₂ (Agrees (schema ix.footer.fields)) rs es :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.whole w h

/-- Characterize the entire eager result including schema and EOS.
The independent frames need no column or cumulative budget premise. -/
theorem whole_iff (w : IndexAt limits.observation.ipc ix)
    (fr : ∀ b ∈ ix.footer.blocks, Framed limits input ix.footer.fields b)
    (result : Σ sig : Silmaril.Relational.Scan.Schema MixedFlat.Field Unit, Trace sig) :
    MixedFlat.File.Events.read limits input = .ok result ↔
      ∃ out es, Ordered limits ix out ∧ List.Forall₂ (Agrees (schema ix.footer.fields)) out es ∧
        result = ⟨schema ix.footer.fields, ⟨es, .eos⟩⟩ :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.whole_iff w fr result

/-- Each event retains its native height, including zero-row events. -/
theorem cuts {es : List (Batch (schema fs))} (h : List.Forall₂ (Agrees (schema fs)) rs es) :
    es.map (·.rowCount) = rs.map MixedFlat.Observed.rowCount :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.cuts h

/-- A record error after an admitted prefix reaches both readers at its
original ordinal. No evidence is required about later payloads. -/
theorem record_error (w : IndexAt limits.observation.ipc ix)
    (split : ix.footer.blocks = bs ++ b :: tail)
    (front : List.Forall₂ (BlockAt limits input ix.footer.fields) bs rs)
    (fit : Within limits.observation ix.footer.fields.length (rows rs))
    {cause : MixedFlat.File.BlockError}
    (bad : MixedFlat.File.readRecord limits input ix.footer.fields b = .error cause) :
    ix.readAt limits bs.length = .error (.batch bs.length cause) ∧
    MixedFlat.File.Events.read limits input = .error (.file (.batch bs.length cause)) :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.record_error w split front fit bad

/-- The eager reader decodes the candidate before checking cumulative
rows, then cells. The check is not a peak-memory bound. -/
theorem budget_error (w : IndexAt limits.observation.ipc ix)
    (split : ix.footer.blocks = bs ++ b :: tail)
    (front : List.Forall₂ (BlockAt limits input ix.footer.fields) bs rs)
    (fit : Within limits.observation ix.footer.fields.length (rows rs))
    {out : MixedFlat.Observed} (candidate : BlockAt limits input ix.footer.fields b out)
    (bad : ¬ Within limits.observation ix.footer.fields.length (rows rs + out.rowCount)) :
    MixedFlat.File.Events.read limits input = .error (.budget bs.length
      (.limit (if rows rs + out.rowCount > limits.observation.totalRows then .totalRows else .totalCells))) :=
  Proofs.Formats.Feather.V2.ByteView.Mixed.File.budget_error w split front fit candidate bad

end Silmaril.Formats.Feather.V2.ByteView.Mixed.File
