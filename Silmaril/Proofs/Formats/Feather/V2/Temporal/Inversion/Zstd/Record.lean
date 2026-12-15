module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Defs
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Compressed
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd.Expansion
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Formats.Feather.V2.Temporal.Metadata.Lz4.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Zstd.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Compressed (step unmap)

public theorem metadata_iff {ipc : Limits} {fields : List Field} {s : KBytes} {rec : RecordBatch} {len : Nat} :
    BodyCompression.readMetadata ipc fields s = .ok ⟨rec, len⟩ ↔
      Nonempty (Metadata.Lz4.BatchAt ipc s rec len 1) ∧ fields.length ≤ ipc.fields ∧
        rec.nodes.length = fields.length ∧ rec.buffers.length = (fields.map fun f => f.type.bufferCount).sum := by
  rw [← BodyCompression.readMetadataWith_zstd]
  exact ⟨Compressed.metadata,
    fun ⟨⟨w⟩, width, nodes, arity⟩ => Metadata.Lz4.read_metadata_with w width nodes arity⟩

public theorem record {limits : BodyCompression.Limits} {schema : SchemaReader.Schema} {prior : Nat}
    {msg body : KBytes} {batch : MixedFlat.Timestamp.Batch}
    (read : MixedDay.Zstd.readRecord limits schema prior msg body = .ok batch) :
    Nonempty (MixedDay.Zstd.RecordAt limits schema prior msg body batch) ∧
      BodyCompression.Internal.compactSource 32 body = true := by
  unfold MixedDay.Zstd.readRecord at read
  dsimp only at read
  split at read <;> try contradiction
  rename_i little
  split at read <;> try contradiction
  rename_i width
  obtain ⟨fields, bound, read⟩ := step read
  obtain ⟨⟨rec, len⟩, parsed, read⟩ := step read
  obtain ⟨_, paid, read⟩ := step read
  obtain ⟨out, decoded, read⟩ := step read
  have binding := MixedDay.Reader.bindings.mp (unmap bound)
  obtain ⟨⟨hdr⟩, _, nodes, arity⟩ := metadata_iff.mp (unmap parsed)
  obtain ⟨rows, cells⟩ := Compressed.budget (unmap paid)
  have decoded := unmap decoded
  obtain ⟨extent, wire, compact⟩ := expanded decoded
  change len = body.len at extent
  subst len
  -- Use the original expansion for the ordered assignment and column
  -- witnesses. Determinism identifies its exact aligned logical windows.
  obtain ⟨_, same, _, _, parts, _, padded, _⟩ := MixedDay.Zstd.expand wire compact
  cases Except.ok.inj (decoded.symm.trans same)
  rw [parts] at read
  let p := MixedDay.Zstd.packed body out
  have slots : MixedFlat.Timestamp.readParsed limits.observation fields {rec with buffers := p.1}
      p.2.len p.2 = .ok batch := unmap read
  obtain ⟨assignment, size, height, cols⟩ := Compressed.logical slots
  exact ⟨⟨{
    fields := fields, little := not_not.mp little, width := Nat.le_of_not_gt width, binding := binding,
    record := rec, metadata := hdr, nodes := by simpa using nodes, arity := arity,
    rowLimit := rows, cellLimit := cells, expanded := out, wire := wire,
    logicalLimit := padded.symm.le.trans size, assignment := assignment, rows := height,
    columns := cols }⟩, compact⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Zstd
