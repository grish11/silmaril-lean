module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Thms
public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.ExampleBytes
import all Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Fixture

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc

open Silmaril.Formats Silmaril.Formats.Parquet
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Examples (limits fields source rows)
open Arrow.RecursiveSchema.Binary.Stream (read)

public theorem strict :
    let ipc : Arrow.RecursiveSchema.Binary.Stream.Limits :=
      { schema := { depth := 1, ipc := { batches := 1, fields := 1, rows := 12, metadataBytes := 152, bodyBytes := 56 } },
        slots := 12 }
    let bytes := wire fields [rows]
    convert limits ⟨73, 92⟩ ipc source = .ok bytes ∧ bytes.len = 384 ∧
    (∃ trace, read ipc bytes = .ok trace ∧ trace.schema = schema fields ∧
      trace.batches.map (·.observed) = [batch fields rows] ∧ trace.terminal = .eos 1 376) ∧
    convert limits ⟨73, 92⟩ { ipc with schema.ipc.batches := 0 } source = .error (.writer (.batchLimit 1 0)) := by
  intro ipc bytes
  have caps : Bounds ipc fields [12] := by
    refine ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
    intro n h
    cases List.mem_singleton.mp h
    decide +kernel
  obtain ⟨success, _, _, tr, off, rd, _, desc, batches, _, _, eos, size⟩ :=
    convert_complete Fixture.file Fixture.fits caps
  have length : bytes.len = 384 := (wire_length Fixture.file caps).trans (by decide +kernel)
  change off + 8 = bytes.len at size
  have pos : off = 376 := by omega
  subst off
  exact ⟨success, length, ⟨tr, rd, desc, batches, eos⟩, convert_batch_limit Fixture.file Fixture.fits (by decide)⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
