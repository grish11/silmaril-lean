module

public import Silmaril.Formats.Feather.V2.Temporal.Time.File.Defs
public import Silmaril.Formats.Feather.V2.Temporal.Time.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File.Footer
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File.Index
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File.Read
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Time.File.Acceptance

/-! Exact acceptance for bounded, uncompressed IPC V5 files with one
nullable Time field. Only visited batches incur payload checks. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Time.File

variable {ipc : Arrow.Limits} {input : KBytes} {ix : Index}

/-- Exact Time schema and signed Block vector in the footer. -/
theorem footer_iff : readFooter ipc input = .ok ix ↔ Nonempty (FooterAt ipc input ix) :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.footer_iff

/-- Both schemas independently denote the same name, unit and legal
width. The entire contiguous index ends at the pre-footer marker. -/
theorem index_iff : readIndex ipc input = .ok ix ↔ Nonempty (IndexAt ipc input ix) :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.index_iff

variable {limits : Arrow.ObservationLimits} {i prior : Nat} {b : Arrow.FileBlock}
  {y : Result} {xs : Counts} {bs : List Counts} (w : IndexAt limits.ipc input ix)

/-- With the prefix and body extent checked, reusing the index binding
gives exactly the delimited reader, including errors. -/
theorem block_eq (mem : b ∈ ix.blocks)
    (env : Arrow.EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) :
    readBlock limits input ix prior b = Time.readRecord limits (input.slice 16 w.schemaSize)
      (Arrow.DateFile.metadataSlice input b) (Arrow.DateFile.bodySlice input b) prior :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.block_eq w mem env cap

include w in
theorem block_iff (mem : b ∈ ix.blocks) :
    readBlock limits input ix prior b = .ok y ↔
      y.field = ix.field ∧ BlockAt limits.ipc input ix.field.unit b y.ticks ∧
      Budget limits (prior + y.ticks.length) ∧ Valid ix.field.unit y.ticks :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.block_iff w mem

/-- Even absence implies validation of the whole index. -/
theorem indexed_index {result : Option Result} (h : readAt limits input i = .ok result) :
    ∃ ix, Nonempty (IndexAt limits.ipc input ix) :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.indexed_index h

include w in
theorem absent_iff : readAt limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.absent_iff w

include w in
/-- Recover only the selected original payload. Start both budgets at zero. -/
theorem indexed_iff (pos : ix.blocks[i]? = some b) :
    readAt limits input i = .ok (some y) ↔
      y.field = ix.field ∧ BlockAt limits.ipc input ix.field.unit b y.ticks ∧
      Budget limits y.ticks.length ∧ Valid ix.field.unit y.ticks :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.indexed_iff w pos

include w in
theorem indexed_accepted_iff (pos : ix.blocks[i]? = some b)
    (r : BlockAt limits.ipc input ix.field.unit b xs) :
    (∃ y, readAt limits input i = .ok (some y)) ↔ Budget limits xs.length ∧ Valid ix.field.unit xs :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.indexed_accepted_iff w pos r

include w in
/-- One ordered list of signed ticks and nulls per block, including empty batches. -/
theorem whole_iff (out : Table) :
    read limits input = .ok out ↔
      out.field = ix.field ∧ Records limits.ipc input ix out.batches ∧
      Budget limits (total out.batches) ∧ ∀ xs ∈ out.batches, Valid ix.field.unit xs :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.whole_iff w out

include w in
/-- With physical membership, range checks and aggregate limits are
necessary and sufficient for any whole-file output. -/
theorem whole_accepted_iff (rs : Records limits.ipc input ix bs) :
    (∃ out, read limits input = .ok out) ↔ Budget limits (total bs) ∧ ∀ xs ∈ bs, Valid ix.field.unit xs :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.whole_accepted_iff w rs

/-- Success recovers the independent index as well as every record. -/
theorem read_iff (out : Table) :
    read limits input = .ok out ↔
      ∃ ix, Nonempty (IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
        Records limits.ipc input ix out.batches ∧ Budget limits (total out.batches) ∧
        ∀ xs ∈ out.batches, Valid ix.field.unit xs :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.read_iff out

/-- Under whole-file success every fresh lookup agrees at the same ordinal. -/
theorem read_indexed {out : Table} (h : read limits input = .ok out) :
    readAt limits input i = .ok (out.batches[i]?.map (Result.mk out.field)) :=
  Proofs.Formats.Feather.V2.Temporal.Time.File.read_indexed h

end Silmaril.Formats.Feather.V2.Temporal.Time.File
