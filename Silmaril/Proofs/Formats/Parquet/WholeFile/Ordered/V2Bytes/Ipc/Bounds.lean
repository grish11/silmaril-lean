module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer.Thms
import Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Thms
import Silmaril.Formats.Arrow.MetadataWriter.BinarySchema.Thms

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc

open Silmaril.Formats Silmaril.Relational
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary.Writer (Column)
open Silmaril.Formats.Parquet.WholeFile.Ordered.V2Plain.Binary hiding schema batch

variable {s : Schema} {ipc : Arrow.RecursiveSchema.Binary.Stream.Limits}

private theorem sum_const (n k : Nat) : (List.ofFn fun _ : Fin n => k).sum = k * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, ih, Nat.mul_succ, Nat.add_comm]

private theorem metadata (g : Scan.Columns s Cell) :
    Writer.metadataSize (Writer.columns (allFields s) (columns g)) = recordSize s := by
  simp only [Writer.metadataSize, Writer.columns, List.length_ofFn, List.map_ofFn]
  change Arrow.MetadataWriter.Wire.batchSize s.width (List.ofFn fun _ : Fin s.width => 3).sum = _
  rw [sum_const]
  unfold Arrow.MetadataWriter.Wire.batchSize recordSize
  omega

open Arrow.RecursiveSchema.Batch.Writer (padded)

private theorem body (g : Scan.Columns s Cell) :
    ((Writer.columns (allFields s) (columns g)).map Column.extent).sum = bodySize g := by
  unfold Writer.columns bodySize
  rw [List.map_ofFn]
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext i
  change Fin s.width at i
  exact congrArg (fun n => padded ((n + 7) / 8) + (padded (4 * (n + 1)) + padded (payload g i)))
    (g.length_eq i)

public theorem bounds {gs : List (Scan.Columns s Cell)} (h : Bounds ipc gs) :
    Writer.Bounds ipc (allFields s) (gs.map columns) := by
  refine ⟨by simpa using h.batches, h.fields, h.depth, h.metadata, h.signedMetadata, ?_⟩
  intro _ mem
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mem
  have r := h.records g hg
  have width : (Writer.columns (allFields s) (columns g)).length = s.width := List.length_ofFn
  refine ⟨r.rows, r.signedRows, by rw [width]; exact h.fields, by rw [width]; exact h.depth,
    by rw [width]; exact r.slots, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact r.offsets i
  · rw [metadata]; exact r.metadata
  · rw [metadata]; exact r.signedMetadata
  · rw [body]; exact r.body
  · rw [body]; exact r.signedBody

open Arrow.RecursiveSchema.Writer.Wire (metadataSize fieldSize)

private theorem header_length {gs : List (Scan.Columns s Cell)} (h : Bounds ipc gs) :
    (Writer.header (allFields s)).len = 8 + schemaSize s := by
  have width : (schema s).fields.length = s.width := List.length_ofFn
  have size : metadataSize (schema s) = schemaSize s := by
    simp [metadataSize, schemaSize, Writer.schemaSize, schema, Parquet.WholeFile.Ordered.V2Plain.Binary.schema,
      field, allFields, physical, fieldSize, Function.comp_def]
  have len := (Arrow.MetadataWriter.readSchema_binary ipc.schema (schema s)
    (by intro f mem; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem; exact ⟨_, _, .inr rfl⟩)
    (width ▸ h.fields) (fun ne => h.depth (width ▸ List.length_pos_iff.mpr ne))
    (size ▸ h.signedMetadata) (size ▸ h.metadata)).2.1
  exact congrArg (8 + ·) (len.trans size)

private def frames (gs : List (Scan.Columns s Cell)) : KBytes :=
  ((gs.map columns).map fun g => Writer.frame g.rowCount (Writer.columns (allFields s) g)).foldr
    (· ++ ·) Arrow.StreamWriter.eos

public theorem wire_length {gs : List (Scan.Columns s Cell)} (h : Bounds ipc gs)
    (present : ∀ g ∈ gs, RequiredSlots (allFields s) (columns g)) :
    (wire gs).len = 8 + schemaSize s + (gs.map fun g => 8 + recordSize s + bodySize g).sum + 8 := by
  have records (xs : List (Scan.Columns s Cell)) (sub : xs ⊆ gs) :
      (frames xs).len = (xs.map fun g => 8 + recordSize s + bodySize g).sum + 8 := by
    induction xs with
    | nil => rfl
    | cons g xs ih =>
      have mem := sub List.mem_cons_self
      have len := (Writer.frame_group (allFields s) (columns g) (present g mem)
        ((bounds h).records _ (List.mem_map_of_mem mem))).2
      change (Writer.frame (columns g).rowCount (Writer.columns (allFields s) (columns g))).len + (frames xs).len = _
      rw [len, metadata, body, ih (fun _ h => sub (.tail _ h))]
      simp [Nat.add_assoc]
  change (Writer.header (allFields s)).len + (frames gs).len = _
  rw [header_length h, records gs (by simp), ← Nat.add_assoc]

public theorem zero_record {g : Scan.Columns s Cell} (zero : g.rowCount = 0) (h : Bounds ipc [g]) :
    (batch g).rows = [] ∧ bodySize g = 8 * s.width ∧
      (wire [g]).len = (wire (s := s) []).len + 8 + recordSize s + 8 * s.width ∧
      wire [g] ≠ wire (s := s) [] := by
  have empty (i : Fin s.width) : g.values i = [] :=
    List.length_eq_zero_iff.mp ((g.length_eq i).trans zero)
  have slots : ∀ c ∈ [g], RequiredSlots (allFields s) (columns c) := by
    intro c mem i _ v hv
    cases List.mem_singleton.mp mem
    change Fin s.width at i
    change Option Bytes at v
    change v ∈ g.values i at hv
    rw [empty] at hv
    cases hv
  have bytes : bodySize g = 8 * s.width := by
    simp only [bodySize, zero, payload, empty, Column.windows, List.map_nil, List.sum_nil]
    exact sum_const s.width 8
  have size := wire_length h slots
  have no : (wire (s := s) []).len = 8 + schemaSize s + 8 := congrArg (· + 8) (header_length h)
  simp only [List.map_singleton, List.sum_singleton, bytes] at size
  refine ⟨List.length_eq_zero_iff.mp ((batch_count (allFields s) (columns g)).2.trans zero),
    bytes, by omega, ?_⟩
  intro same
  rw [same] at size
  omega

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.V2Bytes.Ipc
