module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc.Defs
import Silmaril.Formats.Arrow.MetadataWriter.BinarySchema.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Prelude.Bytes.Thms
import all Silmaril.Formats.Arrow.RecursiveSchema.Writer.Defs

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc

open Silmaril.Formats Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc
open Arrow.RecursiveSchema.Writer (Budget checkSize planWith planFields planFieldWith)
open Arrow.RecursiveSchema.Writer.Wire (fieldSize fieldPrefixSize schemaPrefixSize)
open Arrow.RecursiveSchema.Binary.Stream.Writer (serializeSchema)
open Arrow.StreamWriter (Window)

variable {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

private def cost (f : String × FlatColumn.Layout) := fieldPrefixSize f.1 0

private theorem check {n : Nat} (small : n < 2^31) (cap : n ≤ ipc.schema.ipc.metadataBytes) :
    checkSize ipc.schema n = .ok () := by
  simp only [checkSize, Nat.not_le.mpr small, Nat.not_lt.mpr cap, ↓reduceIte]

private theorem fields (fs : List (String × FlatColumn.Layout)) (b : Budget)
    (depth : fs ≠ [] → 0 < ipc.schema.depth) (room : b.fields + fs.length ≤ ipc.schema.ipc.fields)
    (small : b.bytes + (fs.map cost).sum < 2^31) (cap : b.bytes + (fs.map cost).sum ≤ ipc.schema.ipc.metadataBytes) :
    planFields (planFieldWith id ipc.schema ipc.schema.depth) (fs.map field) b =
      .ok ⟨b.fields + fs.length, b.bytes + (fs.map cost).sum⟩ := by
  induction fs generalizing b with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.length_cons, List.sum_cons] at room small cap
    have roomOne : b.fields < ipc.schema.ipc.fields := by omega
    have size := check (ipc := ipc) (n := b.bytes + cost f) (by omega) (by omega)
    let next : Budget := ⟨b.fields + 1, b.bytes + cost f⟩
    have fuel := depth (by simp)
    have one : planFieldWith id ipc.schema ipc.schema.depth (field f) b = .ok next := by
      cases d : ipc.schema.depth with
      | zero => omega
      | succ d =>
        obtain ⟨name, k⟩ := f
        simp [planFieldWith, planFields, field, Arrow.RecursiveSchema.Writer.kindArity,
          Arrow.RecursiveSchema.validArity, Nat.not_le.mpr roomOne, cost, next, bind, Except.bind] at size ⊢
        rw [size]
    have more := ih next (fun _ => fuel) (by dsimp [next]; omega) (by dsimp [next]; omega) (by dsimp [next]; omega)
    simp only [List.map_cons, planFields, one, bind, Except.bind, more, List.length_cons, List.sum_cons]
    simp [next, Nat.add_assoc, Nat.add_comm 1]

variable (s : WholeFile.Ordered.V2Int64.Schema)

public theorem serialize_schema (caps : SchemaBounds ipc s) :
    serializeSchema ipc.schema (schema s) = .ok (header s) := by
  obtain ⟨width, depth, metadata, signed⟩ := caps
  let fs := List.ofFn fun j => s.kind j
  have len : fs.length = s.width := List.length_ofFn
  have eq : (schema s).fields = fs.map field := by simp [schema, fs, Function.comp_def]
  have size : schemaSize s = schemaPrefixSize s.width + (fs.map cost).sum := by
    simp [schemaSize, fs, cost, Function.comp_def]
  have small := size ▸ signed
  have cap := size ▸ metadata
  have first := check (ipc := ipc) (n := schemaPrefixSize s.width) (by omega) (by omega)
  have rest := fields (ipc := ipc) fs ⟨0, schemaPrefixSize s.width⟩
    (fun h => depth (len ▸ List.length_pos_iff.mpr h)) (by simpa [len] using width) small cap
  simp only [serializeSchema, Arrow.RecursiveSchema.Writer.serializeFrameWith, planWith, eq, List.length_map,
    len, first, rest, bind, Except.bind, pure, Except.pure, header, size]

public theorem open_schema (caps : SchemaBounds ipc s) (suffix : KBytes) (valid : suffix.wf = true) :
    Arrow.RecursiveSchema.readFrameFor Arrow.RecursiveSchema.Binary.Kind ipc.schema (header s ++ suffix) =
        .ok (schema s, 8 + schemaSize s) ∧
      (header s).len = 8 + schemaSize s ∧ (header s).len % 8 = 0 := by
  have width : (schema s).fields.length = s.width := List.length_ofFn
  have size : Arrow.RecursiveSchema.Writer.Wire.metadataSize (schema s) = schemaSize s := by
    have one (f : String × FlatColumn.Layout) : fieldSize (field f) = fieldPrefixSize f.1 0 := by
      simp [field, fieldSize]
    simp [Arrow.RecursiveSchema.Writer.Wire.metadataSize, schemaSize, schema, one, Function.comp_def]
  obtain ⟨ok, len, pos, aligned, read⟩ := Arrow.MetadataWriter.readSchema_int64 ipc.schema (schema s)
    (by
      intro f mem
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
      exact ⟨_, _, rfl⟩)
    (width ▸ caps.fields) (fun h => caps.depth (width ▸ List.length_pos_iff.mpr h))
    (size ▸ caps.signedMetadata) (size ▸ caps.metadata)
  rw [size] at len
  rw [len] at pos aligned read
  have total : (header s).len = 8 + schemaSize s := congrArg (8 + ·) len
  have hw : (header s).wf = true := KBytes.wf_append rfl ok
  have wf : (header s ++ suffix).wf = true := KBytes.wf_append hw valid
  have w : Window (header s) (header s ++ suffix) 0 := .left .self _
  have env := w.readEnvelope_at rfl hw (Arrow.StreamWriter.readEnvelope_of_metadata
    pos caps.signedMetadata aligned caps.metadata len.ge)
  have part := w.slice 8 (schemaSize s) (by omega)
  change (header s ++ suffix).slice 8 _ = (header s).slice 8 _ at part
  rw [show (header s).slice 8 _ = _ from Arrow.StreamWriter.metadataPrefixWindow pos] at part
  refine ⟨?_, total, by omega⟩
  simp [Arrow.RecursiveSchema.readFrameFor, wf, env, part, read, Except.mapError, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Int64.Ipc
