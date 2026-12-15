module

public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.File.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.Mixed.Thms
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.File.Index
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.File.Read
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.Mixed.File.Precision

/-! Ordered, uncompressed mixed Decimal128 files under independent physical
witnesses. Checked mode uses the mathematical coefficient bound, without
claiming equivalence to PyArrow full validation. No converse from arbitrary
parser success is asserted. -/

public section

namespace Silmaril.Formats.Feather.V2.Decimal128.Mixed.File

open Arrow

variable {ipc : Limits} {limits : ObservationLimits} {s input : KBytes} {ix : Index}
  {b : FileBlock} {x : Batch} {i : Nat} {xs : List Batch}

/-- The footer fixes the ordered fields and the original block vector. -/
theorem footer (w : FooterAt ipc s ix) : readFooter ipc s = .ok ix :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.footer w

/-- Compare both normalized lists at every position. Repeated names are
legal. Default and explicit width 128 agree. Different precisions, signed
scales or companion tags at a position entail a mismatch. -/
theorem index_eq {fs : List Mixed.Field} (w : Layout ipc input ix fs) :
    readIndex ipc input =
      if fs ≠ ix.fields then .error .schemaMismatch
      else if ix.fields.all supportedZone then .ok ix else .error .unsupportedZone :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.index_eq w

/-- Validate the schemas, entire index and pre-footer marker without decoding a payload. -/
theorem index (w : IndexAt ipc input ix) : readIndex ipc input = .ok ix :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.index w

/-- Reusing the index fields gives the delimited mixed reader on the
original slices, including any metadata, budget or column error. -/
theorem block_eq (w : IndexAt limits.ipc input ix) (mem : b ∈ ix.blocks)
    (env : EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) (prior : Nat) :
    readBlock limits input ix prior b =
      Mixed.readRecord limits (input.slice 16 w.schemaSize) (DateFile.metadataSlice input b)
        (DateFile.bodySlice input b) prior :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.block_eq w mem env cap prior

variable {mode : Mode}

/-- A missing ordinal is distinct from an empty or invalid selected record. -/
theorem absent_iff (w : IndexAt limits.ipc input ix) :
    readAt mode limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.absent_iff w

/-- Only the selected block needs a payload witness. Its prior row count is zero. -/
theorem indexed_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) (y : Mixed.Result) :
    readAt mode limits input i = .ok (some y) ↔ Budget limits ix x.rows ∧ Observed mode ix x y :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.indexed_iff w pos r y

/-- Companion validity and any requested precision checks apply only to the selected payload. -/
theorem indexed_accepted_iff (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) :
    (∃ y, readAt mode limits input i = .ok (some y)) ↔ Budget limits ix x.rows ∧ x.valid mode :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.indexed_accepted_iff w pos r

/-- Preserve every cut, including empty batches, under cumulative row and cell limits. -/
theorem whole_iff (w : IndexAt limits.ipc input ix) (rs : Records w xs) (out : Table) :
    read mode limits input = .ok out ↔ Budget limits ix (xs.map Batch.rows).sum ∧
      out.fields = ix.fields ∧ List.Forall₂ (Observed mode ix) xs out.batches :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.whole_iff w rs out

/-- Both modes retain companion validity. Only checked mode restricts present decimal coefficients. -/
theorem whole_accepted_iff (w : IndexAt limits.ipc input ix) (rs : Records w xs) :
    (∃ out, read mode limits input = .ok out) ↔
      Budget limits ix (xs.map Batch.rows).sum ∧ ∀ x ∈ xs, x.valid mode :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.whole_accepted_iff w rs

/-- A fresh lookup agrees with the corresponding batch of a successful whole read. -/
theorem read_indexed {out : Table} (h : read mode limits input = .ok out) :
    readAt mode limits input i = .ok out.batches[i]? :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.read_indexed h

variable {j : Nat} {y : Mixed.Result}

/-- A first failing field does not prevent physical lookup at this batch. -/
theorem indexed_precision_error (w : IndexAt limits.ipc input ix) (pos : ix.blocks[i]? = some b)
    (r : BlockAt w b x) (cap : Budget limits ix x.rows)
    (obs : Observed .physical ix x y) (bad : x.firstFailure j) :
    readAt .physical limits input i = .ok (some y) ∧
      readAt .checked limits input i = .error (.record i (.precision j)) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.indexed_precision_error w pos r cap obs bad

/-- Given a valid prefix and sufficient budget through the failing batch,
report its first defective field. No later payload witness is required. -/
theorem first_precision_error (w : IndexAt limits.ipc input ix) {earlier rest : List FileBlock}
    (order : ix.blocks = earlier ++ b :: rest)
    (rs : List.Forall₂ (fun b x => Nonempty (BlockAt w b x)) earlier xs)
    (good : ∀ t ∈ xs, t.valid .checked)
    (r : BlockAt w b x) (cap : Budget limits ix ((xs.map Batch.rows).sum + x.rows))
    (obs : Observed .physical ix x y) (bad : x.firstFailure j) :
    read .checked limits input = .error (.record earlier.length (.precision j)) :=
  Proofs.Formats.Feather.V2.Decimal128.Mixed.File.first_precision_error w order rs good r cap obs bad

end Silmaril.Formats.Feather.V2.Decimal128.Mixed.File
