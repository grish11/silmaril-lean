module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.File.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.File.Acceptance

/-! Exact whole-file and indexed acceptance for mixed IPC V5 BUFFER/ZSTD.
Each visited compressed descriptor carries one bounded dictionary-free
standard frame. Empty descriptors and IPC -1 literals require no frame. -/

public section

namespace Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.File

open Arrow
open Lz4.File (Index IndexAt body Compact)
open MixedFlat.Timestamp (Batch)

variable {limits : BodyCompression.Limits} {input : KBytes} {ix : Index}

/-- At a checked index position, the only additional budget charges
for preceding batches are the cumulative row and cell counts. -/
theorem block_iff {b : FileBlock} {t : Batch} {prior : Nat}
    (w : IndexAt limits.observation.ipc input ix) (mem : b ∈ ix.blocks) :
    readBlock limits input ix.schema prior b = .ok t ↔
      Nonempty (BlockAt limits input ix.schema b t) ∧
        BodyCompression.Internal.compactSource 32 (body input b) = true ∧
        prior + t.rowCount ≤ limits.observation.totalRows ∧
        ix.fields.length * (prior + t.rowCount) ≤ limits.observation.totalCells :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.File.block_iff w mem

/-- Every footer entry is witnessed in order, preserving the logical
schema and original batch cuts. Compactness concerns the exact body
slices. With no blocks there is no record-level codec or tree check. -/
theorem read_iff {result : MixedDay.Reader.Result} :
    MixedDay.Zstd.File.read limits input = .ok result ↔
      ∃ w : FileAt limits input result.schema result.storage, Compact input w.blocks :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.File.read_iff

/-- Only the selected payload needs a standalone record witness
and a compact source tree. Index coverage includes all block extents. -/
theorem indexed_iff {i : Nat} {result : MixedDay.Reader.Result} :
    readAt limits input i = .ok result ↔
      ∃ (ix : Index) (b : FileBlock) (t : Batch),
        Nonempty (IndexAt limits.observation.ipc input ix) ∧ ix.blocks[i]? = some b ∧
        Nonempty (BlockAt limits input ix.schema b t) ∧
        BodyCompression.Internal.compactSource 32 (body input b) = true ∧
        result = ⟨ix.schema, ⟨ix.fields, [t]⟩⟩ :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.File.indexed_iff

/-- The indexed read agrees with the corresponding whole-file batch.
At every logical DATE/DAY position, native decoding on the expanded
buffers retains the signed epoch days and nulls. -/
theorem batch {schema : SchemaReader.Schema} {storage : MixedFlat.Timestamp.Stream}
    (w : FileAt limits input schema storage) (compact : Compact input w.blocks)
    (j : Nat) (hj : j < storage.batches.length) :
    let b := w.blocks[j]'(w.records.length_eq.symm ▸ hj)
    let t := storage.batches[j]
    readAt limits input j = .ok ⟨schema, ⟨storage.fields, [t]⟩⟩ ∧
      ∃ r : BlockAt limits input schema b t, r.record.fields = storage.fields ∧
        ∀ i name, schema.fields[i]? = some ⟨name, true, .date .day⟩ →
          MixedDay.DayRead limits.observation.ipc (MixedDay.Zstd.packed (body input b) r.record.expanded).2
            r.record.assignment.groups t.columns i :=
  Proofs.Formats.Feather.V2.Temporal.MixedDay.Zstd.File.batch w compact j hj

end Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.File
