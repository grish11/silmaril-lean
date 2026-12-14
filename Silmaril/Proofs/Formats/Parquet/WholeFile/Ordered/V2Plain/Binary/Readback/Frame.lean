module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Defs
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Metadata
import Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback.Rows
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Writer.Packed.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Batch.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2Plain (File)
open Parquet.WholeFile.Ordered.V2Plain.Binary (batch schema field)
open Parquet.WholeFile.Ordered.V2Plain.Binary.Writer
open Arrow.RecursiveSchema
open Arrow.StreamWriter (Window emitFrame)

variable {limits : Parquet.Int32ByteArrayGroup.Limits} (file : File limits) (q : Scan.Projection file.schema)
  (g : Scan.Columns file.schema Parquet.WholeFile.Value) {ipc : Binary.Stream.Limits}

public theorem read_record_at (mem : g ∈ file.groups) (caps : RecordBounds ipc g.rowCount (columns q g))
    {input : KBytes} {start : Nat} (wf : input.wf = true) (aligned : start % 8 = 0)
    (atRecord : Window (frame g.rowCount (columns q g)) input start) :
    ∃ f, Batch.readFrame ipc (schema q) input start = .ok f ∧
      Binary.Stream.observer.decode f = .ok (batch q g) ∧
      f.next = start + (frame g.rowCount (columns q g)).len ∧ f.next % 8 = 0 := by
  let cs := columns q g
  let r := record g.rowCount cs
  let part := frame g.rowCount cs
  let size := Arrow.MetadataWriter.wireSize r.message
  have written : emitFrame ipc.schema.ipc r.message r.body = .ok part := (frame_record file q g mem caps).1
  obtain ⟨ok, len, env, msg, body, read, bytes⟩ := Arrow.StreamWriter.emitFrame_exact written
  change part.len = 8 + size + r.body.len at len
  have envelope := atRecord.readEnvelope_at aligned ok env
  let m := input.slice (start + 8) size
  have metadata : Arrow.readMessage ipc.schema.ipc m = .ok r.message := by
    unfold m
    rw [atRecord.slice 8 size (by change 8 + size ≤ part.len; omega)]
    exact msg
  obtain ⟨h, header, count, extent, nodes, buffers, ns, bs⟩ := indexed_metadata metadata
  change h.rowCount = g.rowCount at count
  change h.bodyLength = r.body.len at extent
  have data : Arrow.readBody ipc.schema.ipc input (start + 8 + size) h.bodyLength = .ok body := by
    rw [extent, Nat.add_assoc]
    exact atRecord.readBody_at aligned read
  obtain ⟨alignedBody, alignedSize, _, bound, slice⟩ := (Arrow.readBody_iff _ _ _ _ _).mp data
  have valid := slice.symm ▸ KBytes.wf_slice _ _ _ wf bound
  have width := (Arrow.body_exact wf data).1.trans extent
  let a : Batch.Carrier := ⟨m, h, body, ipc.slots⟩
  have layouts : ∃ r, Batch.partition a ipc.schema.depth (schema q) = .ok r ∧
      List.Forall₂ (LayoutOf body) cs r.fields.layouts := by
    have fields : schema q = ⟨cs.map fun c => field c.declaration⟩ := congrArg Schema.mk (fields_eq q g)
    rw [fields]
    apply partition_complete cs ipc.schema.depth (fun h => caps.depth (List.length_pos_iff.mpr h)) _ _ _ _
      r.metadata.buffers buffers.symm bs valid
    · change Arrow.BuffersFit body.len 0 _
      rw [width]
      exact Arrow.Writer.packBuffers_fits _
    · change Arrow.Writer.PackedWire body.toList 0 _ _
      rw [bytes]
      exact Arrow.Writer.packBuffers_exact _ (pieces_wf cs)
    · intro c hc
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
      exact (g.length_eq _).trans count.symm
    · change cs.length * h.rowCount ≤ ipc.slots
      rw [count]; exact caps.slots
    · simpa [a, r, record] using nodes.symm
    · intro j hj
      simpa [a, r, record] using ns j (by simpa [r, record] using hj)
  obtain ⟨layout, checked, matched⟩ := layouts
  let f : Batch.Frame ipc (schema q) input start := ⟨size, h, body, layout, wf, envelope, header, data⟩
  refine ⟨f, ?_, observe file q g mem caps f count matched, ?_, ?_⟩
  · rw [Batch.readFrame_of_envelope wf envelope]
    change Batch.readMetadataFrame ipc (schema q) input start size wf envelope = .ok f
    change Wire.batchHeaderFor (Batch.LayoutKind.buffersPerField (K := Binary.Kind)) _ _ = _ at header
    dsimp only [a, m] at checked header
    simp only [Batch.readMetadataFrame, Batch.witness_ok header, Batch.witness_ok data, checked,
      Except.mapError, bind, Except.bind, pure, Except.pure]
    rfl
  · change start + 8 + size + h.bodyLength = start + part.len
    omega
  · change (start + 8 + size + h.bodyLength) % 8 = 0
    omega

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Readback
