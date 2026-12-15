module

public import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Defs
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Compressed
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Reader.Thms
import Silmaril.Formats.Feather.V2.Temporal.MixedDay.Lz4.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2.Temporal
open Compressed (step unmap)

public theorem metadata {ipc : Limits} {fields : List Field} {s : KBytes} {rec : RecordBatch} {len : Nat}
    (read : BodyCompression.readLz4Metadata ipc fields s = .ok ⟨rec, len⟩) :
    Nonempty (Metadata.Lz4.BatchAt ipc s rec len) ∧ fields.length ≤ ipc.fields ∧
      rec.nodes.length = fields.length ∧ rec.buffers.length = (fields.map fun f => f.type.bufferCount).sum := by
  rw [← BodyCompression.readMetadataWith_lz4] at read
  exact Compressed.metadata read

open BodyCompression.Lz4Frame (Expanded BodyWire)

variable {codec : BodyCompression.Lz4Frame.Limits} {body : KBytes}

-- Expansion already has a byte-level soundness theorem. Additionally
-- recover the tree guard from preflight, before any buffer was decoded.
public theorem expanded {len : Nat} {ds : List Buffer} {out : List Expanded}
    (h : BodyCompression.Lz4Frame.readBody codec len body ds = .ok out) :
    BodyWire codec len body ds out ∧ BodyCompression.Internal.compactSource 32 body = true := by
  refine ⟨BodyCompression.Lz4Frame.readBody_sound h, ?_⟩
  obtain ⟨_, prep, _⟩ := step h
  unfold BodyCompression.Lz4Frame.Internal.prepare at prep
  split at prep <;> try contradiction
  split at prep <;> try contradiction
  obtain ⟨_, _, prep⟩ := step prep
  split at prep <;> first | contradiction | exact not_not.mp (by assumption)

public theorem record {limits : ObservationLimits} {schema : SchemaReader.Schema} {prior : Nat}
    {msg : KBytes} {batch : MixedFlat.Timestamp.Batch}
    (read : MixedDay.Lz4.readRecord limits codec schema prior msg body = .ok batch) :
    Nonempty (MixedDay.Lz4.RecordAt limits codec schema prior msg body batch) ∧
      BodyCompression.Internal.compactSource 32 body = true := by
  unfold MixedDay.Lz4.readRecord at read
  dsimp only at read
  split at read <;> try contradiction
  rename_i little
  split at read <;> try contradiction
  rename_i width
  obtain ⟨fields, bound, read⟩ := step read
  obtain ⟨⟨rec, len⟩, parsed, read⟩ := step read
  split at read <;> try contradiction
  rename_i physical
  obtain ⟨_, paid, read⟩ := step read
  obtain ⟨out, decoded, read⟩ := step read
  have binding := MixedDay.Reader.bindings.mp (unmap bound)
  obtain ⟨⟨hdr⟩, _, nodes, arity⟩ := metadata (unmap parsed)
  have decoded := unmap decoded
  obtain ⟨wire, compact⟩ := expanded decoded
  have extent : len = body.len := wire.extent
  subst len
  obtain ⟨rows, cells⟩ := Compressed.budget (unmap paid)
  -- The native output itself supplies the independent buffer witnesses.
  -- Identify the same repacked windows before recovering column evidence.
  obtain ⟨xs, same, _, _, parts, _, _⟩ := MixedDay.Lz4.expand wire compact
  cases Except.ok.inj (decoded.symm.trans same)
  rw [parts] at read
  let p := MixedDay.Lz4.packed body out
  have slots : MixedFlat.Timestamp.readParsed limits fields {rec with buffers := p.1} p.2.len p.2 =
      .ok batch := unmap read
  obtain ⟨assignment, size, height, cols⟩ := Compressed.logical slots
  exact ⟨⟨{
    fields := fields, little := not_not.mp little, width := Nat.le_of_not_gt width, binding := binding,
    record := rec, metadata := hdr, nodes := by simpa using nodes, arity := arity,
    physicalLimit := Nat.le_of_not_gt physical, rowLimit := rows,
    cellLimit := cells, expanded := out, wire := wire,
    logicalLimit := (MixedDay.Lz4.packed_length wire compact).symm.le.trans size,
    assignment := assignment, rows := height, columns := cols }⟩, compact⟩

end Silmaril.Proofs.Formats.Feather.V2.Temporal.Inversion.Lz4
