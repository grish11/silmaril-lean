module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter Feather.V2.MapInt32
open Arrow.Writer

variable {rs : List Row}

public theorem offsets_len : (offsets rs).length = rs.length + 1 := by
  simp [offsets, Arrow.RecursiveSchema.Batch.Writer.listOffsets]

private theorem pieces_wf : ∀ p ∈ pieces rs, p.wf = true := by
  simp [pieces, emitBitmap, emitWords_wf, KBytes.empty, KBytes.wf]

private theorem descriptors : (packBuffers 0 (pieces rs)).1 = (layout rs).buffers := by
  simp [pieces, packBuffers, layout, Layout.buffers, emitWords_length, emitBitmap_length,
    offsets_len, padded, bitmapSize, show KBytes.empty.len = 0 from rfl,
    show padding 0 = 0 from rfl, Nat.add_assoc]

public theorem extent : (body rs).wf = true ∧ (body rs).len % 8 = 0 ∧
    (body rs).len = size rs.length (entries rs).length := by
  refine ⟨packBuffers_wf _ _ pieces_wf, packBuffers_aligned _ _, ?_⟩
  simp [body, packBuffers_length, pieces, emitWords_length, emitBitmap_length,
    offsets_len, size, padded, bitmapSize, show KBytes.empty.len = 0 from rfl,
    show padding 0 = 0 from rfl, Nat.add_assoc]

private theorem packed_bytes (pos : Nat) (ps : List KBytes) :
    (packBuffers pos ps).2.toList = ps.flatMap (fun p => p.toList ++ (KBytes.zeros (padding p.len)).toList) := by
  induction ps generalizing pos with
  | nil => rfl
  | cons p ps ih => simp [packBuffers, KBytes.toList_append, ih, List.append_assoc]

public theorem packing :
    PackedWire (body rs).toList 0 (pieces rs) (layout rs).buffers ∧
    (body rs).toList = (pieces rs).flatMap (fun p => p.toList ++ (KBytes.zeros (padding p.len)).toList) := by
  rw [← descriptors]
  exact ⟨packBuffers_exact _ pieces_wf, packed_bytes _ _⟩

/-- Exact reads on any well-formed byte tree representing the packed octets. -/
public structure Same (s p : KBytes) : Prop where
  source : s.wf = true
  piece : p.wf = true
  bytes : s.toList = p.toList

public theorem Same.len {s p : KBytes} (h : Same s p) : s.len = p.len := by
  rw [← KBytes.length_toList _ h.source, h.bytes, KBytes.length_toList _ h.piece]

public theorem Same.word {s p : KBytes} (h : Same s p) (i w : Nat) : s.readLE i w = p.readLE i w := by
  rw [KBytes.readLE_eq _ h.source, KBytes.readLE_eq _ h.piece, h.bytes]

public theorem Same.bit {s p : KBytes} (h : Same s p) (i : Nat) :
    Arrow.Body.validAt s i = Arrow.Body.validAt p i := by
  simp only [Arrow.Body.validAt, h.len, KBytes.get?_eq _ h.source, KBytes.get?_eq _ h.piece, h.bytes]

private theorem windows {s : KBytes} (wf : s.wf = true) {pos prev : Nat} {ps : List KBytes}
    {ds : List Arrow.Buffer} (wire : PackedWire s.toList pos ps ds)
    (aligned : pos % 8 = 0) (before : prev ≤ pos)
    (bound : pos + (ps.map fun p => p.len + padding p.len).sum ≤ s.len)
    (valid : ∀ p ∈ ps, p.wf = true) :
    Arrow.BuffersFit s.len prev ds ∧ List.Forall₂ (fun d p => Same (Arrow.Body.sliceBuffer s d) p) ds ps := by
  induction ps generalizing pos prev ds with
  | nil => cases ds <;> simp_all [PackedWire, Arrow.BuffersFit]
  | cons p ps ih =>
    cases ds with
    | nil => exact False.elim wire
    | cons d ds =>
      obtain ⟨rfl, bytes, rest⟩ := wire
      simp only [List.map_cons, List.sum_cons] at bound
      have inside : pos + p.len ≤ s.len := by omega
      have pad := padding_aligned p.len
      obtain ⟨fits, more⟩ := ih rest (by omega) (prev := pos + p.len) (by omega) (by omega)
        (fun x hx => valid x (by simp [hx]))
      exact ⟨⟨⟨before, aligned, inside⟩, fits⟩, .cons
        ⟨KBytes.wf_slice _ _ _ wf inside, valid p (by simp), (KBytes.toList_slice _ _ _ wf inside).trans bytes⟩ more⟩

public theorem regions {s : KBytes} (h : Same s (body rs)) :
    Arrow.BuffersFit s.len 0 (layout rs).buffers ∧
    List.Forall₂ (fun d p => Same (Arrow.Body.sliceBuffer s d) p) (layout rs).buffers (pieces rs) := by
  apply windows h.source (h.bytes.symm ▸ packing.1) rfl (Nat.le_refl 0) _ pieces_wf
  rw [h.len, body, packBuffers_length, Nat.zero_add]

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.BodyWriter
