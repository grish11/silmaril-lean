module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Defs

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
open WholeFile.Ordered.V2Plain hiding File
open Binary.Writer (Column metadataSize)
open Arrow.RecursiveSchema.Batch.Writer (padded)

private theorem sum {cs : List Column} {size : Column → Nat} {n : Nat}
    (all : ∀ c ∈ cs, size c = n) : (cs.map size).sum = cs.length * n := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp [all c (.head _), ih (fun x hx => all x (.tail _ hx)), Nat.add_mul, Nat.add_comm]

public theorem sizes_for (fs : List FlatScan.Field) (q : Scan.Projection (physical fs)) (rs : V2.Rows fs) :
    let cs := Binary.Writer.columns q (columns fs rs)
    cs.length = q.width ∧ (∀ c ∈ cs, c.dataSize = 0) ∧
      metadataSize cs = recordMetadataBytes q.width ∧ (cs.map Column.extent).sum = bodyBytes q.width rs.length := by
  intro cs
  have count : cs.length = q.width := List.length_ofFn
  have one (c : Column) (mem : c ∈ cs) :
      c.dataSize = 0 ∧ c.bufferCount = 2 ∧ c.extent = padded ((rs.length + 7) / 8) + padded (4 * rs.length) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    refine ⟨rfl, rfl, ?_⟩
    have length := (columns fs rs).length_eq (q.index i)
    simp only [Column.extent, length]
    rfl
  refine ⟨count, fun c h => (one c h).1, ?_, ?_⟩
  · rw [metadataSize, sum (fun c h => (one c h).2.1), count]; rfl
  · rw [sum (fun c h => (one c h).2.2), count]; rfl

public theorem sizes (fs : List FlatScan.Field) (rs : V2.Rows fs) :
    let cs := Binary.Writer.columns (identity fs) (columns fs rs)
    cs.length = fs.length ∧ (∀ c ∈ cs, c.dataSize = 0) ∧
      metadataSize cs = recordMetadataBytes fs.length ∧ (cs.map Column.extent).sum = bodyBytes fs.length rs.length :=
  sizes_for fs (identity fs) rs

public theorem bounds {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits} {fs : List FlatScan.Field}
    {parts : List (V2.Rows fs)} (caps : Bounds ipc fs (parts.map List.length)) :
    Binary.Writer.Bounds ipc (identity fs) (parts.map (columns fs)) := by
  refine ⟨by simpa using caps.batches, caps.fields, fun _ => caps.depth, caps.schemaCap, caps.signedSchema, ?_⟩
  intro g mem
  obtain ⟨rs, h, rfl⟩ := List.mem_map.mp mem
  obtain ⟨rows, signed, slots, metadata, small, body, wide⟩ :=
    caps.records rs.length (List.mem_map_of_mem h)
  obtain ⟨len, zero, metadataEq, extent⟩ := sizes fs rs
  exact ⟨rows, signed, len.symm ▸ caps.fields, fun _ => caps.depth, len.symm ▸ slots,
    fun c hc => by rw [zero c hc]; decide,
    metadataEq.symm ▸ metadata, metadataEq.symm ▸ small, extent.symm ▸ body, extent.symm ▸ wide⟩

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
