module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Thms
import Silmaril.Formats.Arrow.MetadataWriter.BinarySchema.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc

open Silmaril.Formats Silmaril.Relational
open Parquet.WholeFile.Ordered.V2SplitInt32 Parquet.WholeFile.Ordered.V2SplitInt32.Ipc
open Parquet.WholeFile.Ordered.V2Plain hiding File
open Binary.Writer (columns Column header frame)
open Arrow.RecursiveSchema.Batch.Writer (padded)

variable {o : Output} {s : Schema} {gs : List (Scan.Columns s Cell)}

private theorem uniform {cs : List Column} {size : Column → Nat} {n : Nat}
    (all : ∀ c ∈ cs, size c = n) : (cs.map size).sum = cs.length * n := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp [all c (.head _), ih (fun x hx => all x (.tail _ hx)), Nat.add_mul, Nat.add_comm]

public theorem sizes (g : Scan.Columns s Cell) :
    let cs := columns (identity s) (liftGroup g)
    cs.length = s.width ∧ (∀ c ∈ cs, c.dataSize = 0) ∧
      Binary.Writer.metadataSize cs = recordMetadataBytes s.width ∧
      (cs.map Column.extent).sum = bodyBytes s.width g.rowCount := by
  intro cs
  have count : cs.length = s.width := List.length_ofFn
  have one (c : Column) (mem : c ∈ cs) :
      c.dataSize = 0 ∧ c.bufferCount = 2 ∧
        c.extent = padded ((g.rowCount + 7) / 8) + padded (4 * g.rowCount) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    refine ⟨rfl, rfl, ?_⟩
    simp only [Column.extent, (liftGroup g).length_eq]
    rfl
  refine ⟨count, fun c h => (one c h).1, ?_, ?_⟩
  · rw [Binary.Writer.metadataSize, uniform (fun c h => (one c h).2.1), count]; rfl
  · rw [uniform (fun c h => (one c h).2.2), count]; rfl

public theorem writer_bounds (caps : Bounds o s (cuts gs)) :
    Binary.Writer.Bounds o.arrow (identity s) (gs.map liftGroup) := by
  refine ⟨by simpa [cuts] using caps.batches, caps.fields, caps.depth, caps.metadata, caps.signedMetadata, ?_⟩
  intro c mem
  obtain ⟨g, h, rfl⟩ := List.mem_map.mp mem
  have r := caps.records g.rowCount (List.mem_map_of_mem h)
  obtain ⟨len, zero, metadataEq, body⟩ := sizes g
  exact ⟨r.rows, r.signedRows, len.symm ▸ caps.fields, len.symm ▸ caps.depth, len.symm ▸ r.slots,
    fun c hc => by rw [zero c hc]; decide,
    metadataEq.symm ▸ r.metadata, metadataEq.symm ▸ r.signedMetadata,
    body.symm ▸ r.body, body.symm ▸ r.signedBody⟩

open Arrow.RecursiveSchema.Writer.Wire (fieldSize fieldPrefixSize metadataSize)

private theorem header_length {ns : List Nat} (caps : Bounds o s ns) :
    (header (identity s)).len = 8 + schemaSize s := by
  have width : (schema s).fields.length = s.width := List.length_ofFn
  have size : metadataSize (schema s) = schemaSize s := by
    have one (f : String × Parquet.WholeFile.Kind) : fieldSize (Binary.field f) = fieldPrefixSize f.1 0 := by
      obtain ⟨_, k⟩ := f
      cases k <;> simp [Binary.field, fieldSize]
    simp [metadataSize, schemaSize, Binary.Writer.schemaSize, schema, Binary.schema, one, Function.comp_def]
  have ok := Arrow.MetadataWriter.readSchema_binary o.arrow.schema (schema s) (by
    intro f mem
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨_, _, .inl rfl⟩)
    (width ▸ caps.fields) (fun ne => caps.depth (width ▸ List.length_pos_iff.mpr ne))
    (size ▸ caps.signedMetadata) (size ▸ caps.metadata)
  exact congrArg (8 + ·) (ok.2.1.trans size)

public theorem wire_length (slots : ∀ g ∈ gs, RequiredSlots g) (caps : Bounds o s (cuts gs)) :
    (wire s gs).len = wireSize s (cuts gs) := by
  have record (g : Scan.Columns s Cell) (h : g ∈ gs) :
      (frame (liftGroup g).rowCount (columns (identity s) (liftGroup g))).len =
        8 + recordMetadataBytes s.width + bodyBytes s.width g.rowCount := by
    have cap := (writer_bounds caps).records (liftGroup g) (List.mem_map_of_mem h)
    rw [(Binary.Writer.frame_group (identity s) (liftGroup g) (slots g h) cap).2,
      (sizes g).2.2.1, (sizes g).2.2.2]
  unfold wire Binary.Writer.wire wireSize cuts
  rw [(Arrow.RecursiveSchema.Stream.Writer.assemble_extent _ _).1, header_length caps]
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left record]

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2SplitInt32.Ipc
