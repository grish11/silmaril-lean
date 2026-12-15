module

public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.Index
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.Read

/-! Ordered, uncompressed mixed Duration files under independent physical
witnesses. No converse from arbitrary parser success is asserted. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File

open Arrow

variable {ipc : Limits} {limits : ObservationLimits} {s input : KBytes} {ix : Index}
  {b : FileBlock} {x : Batch} {i : Nat} {xs : List Batch}

/-- The footer fixes the ordered fields and the original block vector. -/
theorem footer (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.footer w

/-- Compare both normalized lists at every position. Repeated names are
legal. Distinct units disagree even when the names and widths coincide. -/
theorem index_eq {fs : List Mixed.Field} (w : Layout ipc input ix fs) :
    readIndex ipc input =
      if fs ≠ ix.fields then .error .schemaMismatch
      else if ix.fields.all supportedZone then .ok ix else .error .unsupportedZone :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.index_eq w

/-- Validate the schemas, entire index and pre-footer marker without decoding a payload. -/
theorem index (w : IndexAt ipc input ix) : readIndex ipc input = .ok ix :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.index w

/-- Reusing the index fields gives the delimited mixed reader on the
original slices, including any metadata, budget or column error. -/
theorem block_eq (w : IndexAt limits.ipc input ix) (mem : b ∈ ix.blocks)
    (env : EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) (prior : Nat) :
    readBlock limits input ix prior b =
      Mixed.readRecord limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
        (DateFile.bodySlice input b) prior :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.block_eq w mem env cap prior

/-- Charge the preceding rows while retaining each column at its ordinal. -/
theorem block_iff (w : IndexAt limits.ipc input ix) (mem : b ∈ ix.blocks)
    (r : BlockAt w b x) (prior : Nat) (y : Mixed.Result) :
    readBlock limits input ix prior b = .ok y ↔ Budget limits ix (prior + x.rows) ∧ Observed ix x y :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.block_iff w mem r prior y

/-- A missing ordinal is distinct from an empty or invalid selected record. -/
theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.absent_iff w

/-- Only the selected block needs a payload witness. Its prior row count is zero. -/
theorem indexed_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) (y : Mixed.Result) :
    readAt limits input i = .ok (some y) ↔ Budget limits ix x.rows ∧ Observed ix x y :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.indexed_iff w pos r y

/-- Present Time and DATE64 values are checked only in the selected payload. -/
theorem indexed_accepted_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) :
    (∃ y, readAt limits input i = .ok (some y)) ↔ Budget limits ix x.rows ∧ x.valid :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.indexed_accepted_iff w pos r

/-- Preserve every cut, including empty batches, under cumulative row and cell limits. -/
theorem whole_iff (w : IndexAt limits.ipc input ix) (rs : Records w xs) (out : Table) :
    read limits input = .ok out ↔ Budget limits ix (xs.map Batch.rows).sum ∧
      out.fields = ix.fields ∧ List.Forall₂ (Observed ix) xs out.batches :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.whole_iff w rs out

/-- Every visited record must satisfy the semantic checks on present slots. -/
theorem whole_accepted_iff (w : IndexAt limits.ipc input ix) (rs : Records w xs) :
    (∃ out, read limits input = .ok out) ↔
      Budget limits ix (xs.map Batch.rows).sum ∧ ∀ x ∈ xs, x.valid :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.whole_accepted_iff w rs

/-- A fresh lookup agrees with the corresponding batch of a successful whole read. -/
theorem read_indexed {out : Table} (h : read limits input = .ok out) :
    readAt limits input i = .ok out.batches[i]? :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.read_indexed h

/-- A short Duration descriptor invalidates its own ordinal and the whole
read, even at a masked slot. No other payload witness is needed. -/
theorem short_duration (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (env : EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (r : Mixed.LayoutAt limits.ipc (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
      (DateFile.bodySlice input b))
    {j : Nat} {name : String} {u : Duration.TimeUnit} {g : MixedFlat.Group r.batch.rowCount} {bm data : Buffer}
    (field : r.fields[j]? = some ⟨name, .duration u⟩) (group : r.assignment.groups[j]? = some g)
    (pair : g.buffers = [bm, data]) (short : data.length < 8 * r.batch.rowCount) :
    (¬ ∃ y, readAt limits input i = .ok y) ∧ (¬ ∃ out, read limits input = .ok out) :=
  Proofs.Formats.Feather.V2.Temporal.Duration.Mixed.File.short_duration w pos env r field group pair short

end Silmaril.Formats.Feather.V2.Temporal.Duration.Mixed.File
