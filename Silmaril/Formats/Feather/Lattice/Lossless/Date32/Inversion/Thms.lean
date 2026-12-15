module

public import Silmaril.Formats.Feather.Lattice.Lossless.Date32.Defs
import Silmaril.Proofs.Formats.Feather.Lattice.Lossless.Date32.Inversion.File

/-! The existing indexed DATE reader operates under IPC limits. Aggregate
row and cell limits are independent profile conditions. Each native result
must match at its original index, including absence past the last block. -/

public section

namespace Silmaril.Formats.Feather.Lattice.Lossless.Date32.Inversion

open Arrow

variable {limits : ObservationLimits} {input : KBytes} {name : String}

/-- Recover signed epoch days from the actual ordered civil dates.
No representability or additional traversal premise is required. -/
theorem indexed_iff {dates : List DateValues.Column} :
    (∃ idx, DateFile.readIndex limits.ipc input = .ok idx ∧ idx.field = field name ∧
      ∀ i, idx.readAt limits.ipc i = .ok dates[i]?) ∧
      dates.flatten.length ≤ limits.totalRows ∧ dates.flatten.length ≤ limits.totalCells ↔
    ∃ batches, dates = batches.map civil ∧ Nonempty (FileAt limits input name batches) :=
  Proofs.Formats.Feather.Lattice.Lossless.Date32.Inversion.indexed_iff

/-- For specified signed days, characterize independent file membership
without assuming metadata, body or bitmap witnesses. -/
theorem file_iff {batches : List Days} :
    (∃ idx, DateFile.readIndex limits.ipc input = .ok idx ∧ idx.field = field name ∧
      ∀ i, idx.readAt limits.ipc i = .ok (batches.map civil)[i]?) ∧
      batches.flatten.length ≤ limits.totalRows ∧ batches.flatten.length ≤ limits.totalCells ↔
    Nonempty (FileAt limits input name batches) :=
  Proofs.Formats.Feather.Lattice.Lossless.Date32.Inversion.file_iff

end Silmaril.Formats.Feather.Lattice.Lossless.Date32.Inversion
