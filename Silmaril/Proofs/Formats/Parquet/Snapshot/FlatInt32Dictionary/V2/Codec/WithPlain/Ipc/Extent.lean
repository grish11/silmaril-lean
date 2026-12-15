module

public import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Defs
import Silmaril.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Thms
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Slots
import Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc.Bounds
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Thms
import Silmaril.Formats.Arrow.MetadataWriter.BinarySchema.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc

open Silmaril.Formats Silmaril.Formats.Parquet Silmaril.Relational
open Snapshot.FlatInt32Dictionary Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain
open Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
open WholeFile.Ordered.V2Plain hiding File
open Arrow.RecursiveSchema.Writer.Wire (fieldSize fieldPrefixSize metadataSize)
open Binary.Writer (header frame frame_group)

variable {l : Limits} {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

private theorem header_length {fs : List FlatScan.Field} {counts : List Nat} (caps : Bounds ipc fs counts) :
    (header (identity fs)).len = 8 + schemaMetadataBytes fs := by
  let q := identity fs
  have width : (Binary.schema q).fields.length = fs.length := List.length_ofFn
  have size : metadataSize (Binary.schema q) = schemaMetadataBytes fs := by
    have one (f : String × WholeFile.Kind) : fieldSize (Binary.field f) = fieldPrefixSize f.1 0 := by
      obtain ⟨_, k⟩ := f
      cases k <;> simp [Binary.field, fieldSize]
    simp [metadataSize, schemaMetadataBytes, Binary.Writer.schemaSize, Binary.schema, one, Function.comp_def, q]
  have ok := Arrow.MetadataWriter.readSchema_binary ipc.schema (Binary.schema q) (by
    intro f mem
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨_, _, .inl rfl⟩)
    (width ▸ caps.fields) (fun _ => caps.depth) (size ▸ caps.signedSchema) (size ▸ caps.schemaCap)
  exact congrArg (8 + ·) (ok.2.1.trans size)

public theorem extent (file : File l)
    (output : Bounds ipc file.fields (file.metadata.rowGroups.map (·.numRows.toNat))) :
    (wire file.fields file.parts).len = streamBytes file.fields (file.metadata.rowGroups.map (·.numRows.toNat)) := by
  let q := identity file.fields
  have caps := bounds (file.counts.1.symm ▸ output)
  have record (rs : V2.Rows file.fields) (h : rs ∈ file.parts) :
      let g := columns file.fields rs
      (frame g.rowCount (Binary.Writer.columns q g)).len =
        8 + recordMetadataBytes file.fields.length + bodyBytes file.fields.length rs.length := by
    intro g
    have mem : g ∈ file.parts.map (columns file.fields) := List.mem_map_of_mem h
    have len := (frame_group q g (required file g mem) (caps.records g mem)).2
    obtain ⟨_, _, metadataEq, body⟩ := sizes file.fields rs
    rw [len, metadataEq, body]
  unfold wire Binary.Writer.wire streamBytes
  rw [(Arrow.RecursiveSchema.Stream.Writer.assemble_extent _ _).1, header_length output, ← file.counts.1]
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left (fun rs h => record rs h)]

end Silmaril.Proofs.Formats.Parquet.Snapshot.FlatInt32Dictionary.V2.Codec.WithPlain.Ipc
