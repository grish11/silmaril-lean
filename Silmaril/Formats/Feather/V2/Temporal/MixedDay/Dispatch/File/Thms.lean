module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.Acceptance

/-! Exact acceptance for bounded mixed IPC V5 files with independent
compression choices at successive records. LZ4 frames have at most one
independent data block. ZSTD uses the bounded standard frame grammar.
Neither profile uses a dictionary. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File

open Arrow
open Lz4.File (Index IndexAt body)
open MixedFlat.Timestamp (Batch)

variable {limits : Dispatch.Limits} {input : KBytes} {ix : Index}

/-- At a checked position, preceding batches affect only the row and
cell limits. The tag and representation check concern this block. -/
theorem block_iff {b : FileBlock} {t : Batch} {prior : Nat}
    (w : IndexAt limits.observation.ipc input ix) (mem : b ∈ ix.blocks) :
    readBlock limits input ix.schema prior b = .ok t ↔
      (∃ c, BlockAt limits input ix.schema b t c ∧ c.Fits (body input b)) ∧
        prior + t.rowCount ≤ limits.observation.totalRows ∧
        ix.fields.length * (prior + t.rowCount) ≤ limits.observation.totalCells :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.block_iff w mem

/-- One batch per footer entry in order, with the original logical
schema and an independent codec choice for each record. -/
theorem read_iff {result : MixedDay.Reader.Result} :
    Dispatch.File.read limits input = .ok result ↔
      ∃ w : FileAt limits input result.schema result.storage, SourcesFit limits input result.schema w.blocks :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.read_iff

/-- Check the global index and schemas. Only one record needs a
payload witness or a source representation check. -/
theorem indexed_iff {i : Nat} {result : MixedDay.Reader.Result} :
    readAt limits input i = .ok result ↔
      ∃ (ix : Index) (b : FileBlock) (t : Batch),
        Nonempty (IndexAt limits.observation.ipc input ix) ∧ ix.blocks[i]? = some b ∧
        (∃ c, BlockAt limits input ix.schema b t c ∧ c.Fits (body input b)) ∧
        result = ⟨ix.schema, ⟨ix.fields, [t]⟩⟩ :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.indexed_iff

/-- The selected result preserves the original batch cut, including
zero-row batches. DATE/DAY remains distinct in the logical schema. -/
theorem batch {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input schema storage) (fits : SourcesFit limits input schema w.blocks)
    (j : Nat) (hj : j < storage.batches.length) :
    readAt limits input j = .ok ⟨schema, ⟨storage.fields, [storage.batches[j]]⟩⟩ :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File.batch w fits j hj

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Dispatch.File
