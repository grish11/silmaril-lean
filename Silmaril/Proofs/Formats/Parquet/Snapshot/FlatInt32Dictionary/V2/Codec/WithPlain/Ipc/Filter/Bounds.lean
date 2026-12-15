module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter.Defs
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Bounds

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc (columns recordMetadataBytes bodyBytes)
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Projection (request)
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
open WholeFile.Ordered.V2Plain.Binary.Writer (Bounds schemaSize)
open Arrow.RecursiveSchema.Batch.Writer (padded)

variable {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {fs : List FlatScan.Field}

public theorem bounds_iff (q : Scan.Projection (ToIpc.schema fs)) (parts : List (V2.Rows fs)) :
    Bounds ipc (request q) (parts.map (columns fs)) ↔
    parts.length ≤ ipc.schema.ipc.batches ∧ q.width ≤ ipc.schema.ipc.fields ∧
    (0 < q.width → 0 < ipc.schema.depth) ∧
    schemaSize (request q) ≤ ipc.schema.ipc.metadataBytes ∧ schemaSize (request q) < 2^31 ∧
    ∀ n ∈ parts.map List.length,
      n ≤ ipc.schema.ipc.rows ∧ n < 2^63 ∧ q.width * n ≤ ipc.slots ∧
      recordMetadataBytes q.width ≤ ipc.schema.ipc.metadataBytes ∧ recordMetadataBytes q.width < 2^31 ∧
      bodyBytes q.width n ≤ ipc.schema.ipc.bodyBytes ∧ bodyBytes q.width n < 2^63 := by
  constructor
  · intro b
    refine ⟨by simpa using b.batches, b.fields, b.depth, b.metadata, b.signedMetadata, ?_⟩
    intro n mem
    obtain ⟨rs, h, rfl⟩ := List.mem_map.mp mem
    have r := b.records _ (List.mem_map_of_mem h)
    obtain ⟨len, _, metaEq, body⟩ := sizes_for fs (request q) rs
    exact ⟨r.rowsCap, r.signedRows, len ▸ r.slots, metaEq ▸ r.metadata, metaEq ▸ r.signedMetadata,
      body ▸ r.body, body ▸ r.signedBody⟩
  · rintro ⟨count, width, depth, size, signed, records⟩
    refine ⟨by simpa using count, width, depth, size, signed, ?_⟩
    intro g mem
    obtain ⟨rs, h, rfl⟩ := List.mem_map.mp mem
    obtain ⟨rows, small, slots, metadata, narrow, payload, wide⟩ := records _ (List.mem_map_of_mem h)
    obtain ⟨len, zero, metaEq, body⟩ := sizes_for fs (request q) rs
    exact ⟨rows, small, len.symm ▸ width, len.symm ▸ depth, len.symm ▸ slots,
      fun c hc => by rw [zero c hc]; decide,
      metaEq.symm ▸ metadata, metaEq.symm ▸ narrow, body.symm ▸ payload, body.symm ▸ wide⟩

private theorem body_mono {n m : Nat} (width : Nat) (h : n ≤ m) : bodyBytes width n ≤ bodyBytes width m := by
  have align {x y : Nat} (le : x ≤ y) : padded x ≤ padded y := by
    unfold padded Arrow.Writer.padding
    omega
  exact Nat.mul_le_mul_left width (Nat.add_le_add (align (by omega)) (align (by omega)))

public theorem bounds_retained (q : Scan.Projection (ToIpc.schema fs)) (parts : List (V2.Rows fs)) (keep : Predicate)
    (b : Bounds ipc (request q) (parts.map (columns fs))) :
    Bounds ipc (request q) ((retained keep parts).map (columns fs)) := by
  obtain ⟨count, width, depth, size, signed, records⟩ := (bounds_iff q parts).mp b
  apply (bounds_iff q _).mpr
  refine ⟨by simpa [retained] using count, width, depth, size, signed, ?_⟩
  intro n mem
  obtain ⟨_, selected, rfl⟩ := List.mem_map.mp mem
  obtain ⟨rs, h, rfl⟩ := List.mem_map.mp selected
  obtain ⟨rows, small, slots, metadata, narrow, payload, wide⟩ := records _ (List.mem_map_of_mem h)
  have le : (Scan.select (keep (ToIpc.schema fs)) rs).length ≤ rs.length := List.length_filter_le _ _
  have body := body_mono q.width le
  exact ⟨le.trans rows, le.trans_lt small, (Nat.mul_le_mul_left q.width le).trans slots,
    metadata, narrow, body.trans payload, body.trans_lt wide⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Filter
