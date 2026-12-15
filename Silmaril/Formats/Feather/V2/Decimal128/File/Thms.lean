module

public import Silmaril.Formats.Feather.V2.Decimal128.File.Defs
public import Silmaril.Formats.Feather.V2.Decimal128.Thms
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.File.Footer
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.File.Index
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.File.Read
import Silmaril.Proofs.Formats.Feather.V2.Decimal128.File.Acceptance

/-! Exact acceptance for bounded, uncompressed IPC V5 files with one
nullable Decimal128 field. Only visited batches incur payload checks. -/

public section

namespace Silmaril.Formats.Feather.V2.Decimal128.File

variable {ipc : Arrow.Limits} {input : KBytes} {ix : Index}

/-- Exact Decimal128 schema and signed Block vector in the footer. -/
theorem footer_iff : readFooter ipc input = .ok ix ↔ Nonempty (FooterAt ipc input ix) :=
  Proofs.Formats.Feather.V2.Decimal128.File.footer_iff

/-- Given an independently framed file, reject different names, precisions or scales
even when both schemas are individually well formed. -/
theorem index_eq {f : Decimal128.Field} (w : Layout ipc input ix f) :
    readIndex ipc input = if f ≠ ix.field then .error .schemaMismatch else .ok ix :=
  Proofs.Formats.Feather.V2.Decimal128.File.index_eq w

/-- Both schemas denote the same Decimal128. The entire contiguous
index ends at the pre-footer marker. -/
theorem index_iff : readIndex ipc input = .ok ix ↔ Nonempty (IndexAt ipc input ix) :=
  Proofs.Formats.Feather.V2.Decimal128.File.index_iff

variable {limits : Arrow.ObservationLimits} {i prior : Nat} {b : Arrow.FileBlock}
  {y : Result} {xs : Coefficients} {bs : List Coefficients} (w : IndexAt limits.ipc input ix)

/-- With the prefix and body extent checked, reusing the index binding
gives exactly the delimited reader, including errors. -/
theorem block_eq (mem : b ∈ ix.blocks)
    (env : Arrow.EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) :
    readBlock limits input ix prior b = Decimal128.readRecord limits (input.slice 16 w.schemaSize)
      (Arrow.DateFile.metadataSlice input b) (Arrow.DateFile.bodySlice input b) prior :=
  Proofs.Formats.Feather.V2.Decimal128.File.block_eq w mem env cap

include w in
theorem block_iff (mem : b ∈ ix.blocks) :
    readBlock limits input ix prior b = .ok y ↔
      y.field = ix.field ∧ BlockAt limits.ipc input b y.coefficients ∧
      Budget limits (prior + y.coefficients.length) :=
  Proofs.Formats.Feather.V2.Decimal128.File.block_iff w mem

/-- Checking a visited payload gives exactly the precision-checked
record reader on the original delimited bytes, including failures. -/
theorem checked_eq (mem : b ∈ ix.blocks)
    (env : Arrow.EnvelopeWire limits.ipc input.toList b.offset (.metadata (b.metadataLength - 8)))
    (cap : b.bodyLength ≤ limits.ipc.bodyBytes) :
    visit .checked limits input ix prior b = Decimal128.readChecked limits (input.slice 16 w.schemaSize)
      (Arrow.DateFile.metadataSlice input b) (Arrow.DateFile.bodySlice input b) prior :=
  Proofs.Formats.Feather.V2.Decimal128.File.checked_eq w mem env cap

variable {mode : Mode}

include w in
theorem visit_iff (mem : b ∈ ix.blocks) :
    visit mode limits input ix prior b = .ok y ↔
      y.field = ix.field ∧ BlockAt limits.ipc input b y.coefficients ∧
      Budget limits (prior + y.coefficients.length) ∧ mode.Accepts ix.field y.coefficients :=
  Proofs.Formats.Feather.V2.Decimal128.File.visit_iff w mem

/-- Even absence implies validation of the whole index. -/
theorem indexed_index {result : Option Result} (h : readAt mode limits input i = .ok result) :
    ∃ ix, Nonempty (IndexAt limits.ipc input ix) :=
  Proofs.Formats.Feather.V2.Decimal128.File.indexed_index h

include w in
theorem absent_iff : readAt mode limits input i = .ok none ↔ ix.blocks[i]? = none :=
  Proofs.Formats.Feather.V2.Decimal128.File.absent_iff w

include w in
/-- Recover only the selected original payload. Start both budgets at zero. -/
theorem indexed_iff (pos : ix.blocks[i]? = some b) :
    readAt mode limits input i = .ok (some y) ↔
      y.field = ix.field ∧ BlockAt limits.ipc input b y.coefficients ∧
      Budget limits y.coefficients.length ∧ mode.Accepts ix.field y.coefficients :=
  Proofs.Formats.Feather.V2.Decimal128.File.indexed_iff w pos

include w in
theorem indexed_accepted_iff (pos : ix.blocks[i]? = some b)
    (r : BlockAt limits.ipc input b xs) :
    (∃ y, readAt mode limits input i = .ok (some y)) ↔ Budget limits xs.length ∧ mode.Accepts ix.field xs :=
  Proofs.Formats.Feather.V2.Decimal128.File.indexed_accepted_iff w pos r

include w in
/-- One ordered list of signed coefficients and nulls per block, including empty batches. -/
theorem whole_iff (out : Table) :
    read mode limits input = .ok out ↔
      out.field = ix.field ∧ Records limits.ipc input ix out.batches ∧
      Budget limits (total out.batches) ∧ ∀ xs ∈ out.batches, mode.Accepts ix.field xs :=
  Proofs.Formats.Feather.V2.Decimal128.File.whole_iff w out

include w in
/-- For physical reads, cumulative row and cell limits suffice. Checked
reads additionally require precision to hold in every batch. -/
theorem whole_accepted_iff (rs : Records limits.ipc input ix bs) :
    (∃ out, read mode limits input = .ok out) ↔ Budget limits (total bs) ∧ ∀ xs ∈ bs, mode.Accepts ix.field xs :=
  Proofs.Formats.Feather.V2.Decimal128.File.whole_accepted_iff w rs

/-- Success recovers the independent index as well as every record. -/
theorem read_iff (out : Table) :
    read mode limits input = .ok out ↔
      ∃ ix, Nonempty (IndexAt limits.ipc input ix) ∧ out.field = ix.field ∧
        Records limits.ipc input ix out.batches ∧ Budget limits (total out.batches) ∧
        ∀ xs ∈ out.batches, mode.Accepts ix.field xs :=
  Proofs.Formats.Feather.V2.Decimal128.File.read_iff out

/-- Under whole-file success every fresh lookup agrees at the same ordinal. -/
theorem read_indexed {out : Table} (h : read mode limits input = .ok out) :
    readAt mode limits input i = .ok (out.batches[i]?.map (Result.mk out.field)) :=
  Proofs.Formats.Feather.V2.Decimal128.File.read_indexed h

end Silmaril.Formats.Feather.V2.Decimal128.File
