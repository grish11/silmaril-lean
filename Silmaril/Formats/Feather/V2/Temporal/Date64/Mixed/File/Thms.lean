module

public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.Thms
public import Silmaril.Formats.Feather.V2.Temporal.Metadata.Date64.Mixed.Footer.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File.Read

/-! Exact reads under independent structural witnesses for uncompressed
mixed temporal files. No parser-to-witness converse is assumed. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File

open Arrow

variable {limits : ObservationLimits} {input : KBytes} {ix : Index}
  {b : FileBlock} {x : Batch} {i : Nat} {xs : List Batch}

/-- Check both schemas, the entire footer index and the pre-footer marker without reading payloads. -/
theorem index {ipc : Limits} (w : IndexAt ipc input ix) : readIndex ipc input = .ok ix :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File.index w

/-- A matched prefix and bounded indexed extent suffice to reuse the delimited
record reader on the original slices, including its errors. -/
theorem block_eq (w : IndexAt limits.ipc input ix) (mem : b ∈ ix.blocks)
    (env : EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) (prior : Nat) :
    readBlock limits input ix prior b =
      Mixed.readRecord limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
        (DateFile.bodySlice input b) prior :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File.block_eq w mem env cap prior

/-- An absent ordinal is distinct from an empty batch or a malformed selected record. -/
theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File.absent_iff w

/-- Only the selected record needs a physical witness. Its observation budget starts at zero. -/
theorem indexed_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) (y : Mixed.Result) :
    readAt limits input i = .ok (some y) ↔ Budget limits ix x.rows ∧ Observed ix x y :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File.indexed_iff w pos r y

/-- Require whole days only in the selected payload. -/
theorem indexed_accepted_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) :
    (∃ y, readAt limits input i = .ok (some y)) ↔ Budget limits ix x.rows ∧ Mixed.Aligned x.values :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File.indexed_accepted_iff w pos r

/-- Preserve the logical schema and every indexed batch in order. The positional
relation preserves row counts, including zeros, and all typed slots. -/
theorem whole_iff (w : IndexAt limits.ipc input ix) (rs : Records w xs) (out : Table) :
    read limits input = .ok out ↔ Budget limits ix (xs.map Batch.rows).sum ∧
      out.schema = ix.schema ∧ List.Forall₂ (Observed ix) xs out.batches :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File.whole_iff w rs out

/-- Check total rows and cells across all blocks and alignment at every present DATE64 slot. -/
theorem whole_accepted_iff (w : IndexAt limits.ipc input ix) (rs : Records w xs) :
    (∃ out, read limits input = .ok out) ↔
      Budget limits ix (xs.map Batch.rows).sum ∧ ∀ x ∈ xs, Mixed.Aligned x.values :=
  Proofs.Formats.Feather.V2.Temporal.Date64.Mixed.File.whole_accepted_iff w rs

end Silmaril.Formats.Feather.V2.Temporal.Date64.Mixed.File
