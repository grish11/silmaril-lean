module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Defs
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.File.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.File.Sound

/-! Exact acceptance for the opt-in mixed IPC V5 BUFFER/LZ4_FRAME
reader. Compactness concerns the byte tree of each visited slice.
Framed buffers admit at most one independent block and no dictionary ID. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4.File

open Arrow MixedDay.Lz4.File
open MixedFlat.Timestamp (Batch)

variable {limits : ObservationLimits} {codec : BodyCompression.Lz4Frame.Limits}
  {input : KBytes} {result : MixedDay.Reader.Result}

/-- The checked index recovers both matching logical schemas, the ordered
contiguous block extents and the marker immediately before the footer. -/
theorem index_iff {ipc : Limits} {ix : Index} :
    readIndex ipc input = .ok ix ↔ Nonempty (IndexAt ipc input ix) :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.File.index, fun ⟨w⟩ => MixedDay.Lz4.File.index w⟩

/-- Each footer entry corresponds to one batch, even when it has no rows.
The witness includes cumulative row and cell bounds and the original body
windows. An empty index has no slice compactness obligations. -/
theorem read_iff :
    MixedDay.Lz4.File.read limits codec input = .ok result ↔
      ∃ w : FileAt limits codec input result.schema result.storage, Compact input w.blocks :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.File.sound,
    fun ⟨w, compact⟩ => MixedDay.Lz4.File.complete w compact⟩

/-- Indexed reads check the entire index but charge rows and cells only
for the selected batch. Other record messages and bodies need no witness. -/
theorem indexed_iff {i : Nat} :
    readAt limits codec input i = .ok result ↔
      ∃ (ix : Index) (b : FileBlock) (t : Batch),
        Nonempty (IndexAt limits.ipc input ix) ∧ ix.blocks[i]? = some b ∧
        Nonempty (BlockAt limits codec input ix.schema b t) ∧
        BodyCompression.Internal.compactSource 32 (body input b) = true ∧
        result = ⟨ix.schema, ⟨ix.fields, [t]⟩⟩ :=
  ⟨Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4.File.indexed,
    fun ⟨_, _, _, ⟨w⟩, pos, ⟨r⟩, compact, eq⟩ => eq ▸ MixedDay.Lz4.File.indexed w pos r compact⟩

end Silmaril.Formats.Feather.V2.Temporal.Inversion.Lz4.File
