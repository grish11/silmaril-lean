module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Wire
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Emission
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.StreamWriter.Chain
import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.Framing.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter

open Silmaril.Formats Parquet.MapFile.V2Plain
open ToArrow (Groups)
open ToArrow.Ipc ToArrow.Ipc.StreamWriter
open Arrow.StreamWriter (eos Window)

variable {l : Caps} {entryCap : Nat} {name : String} {ps qs : Groups}

private theorem header (ok : Totals l name ps) :
    Header l (bytes name ps) name (SchemaWriter.size name.utf8ByteSize) := by
  obtain ⟨wf, len⟩ := tail_extent ps
  exact SchemaWriter.header (len.symm ▸ ok.2.2.2) wf

public theorem cut (ok : Fits l entryCap name (ps ++ qs)) :
    Prefix l (bytes name (ps ++ qs)) name (SchemaWriter.size name.utf8ByteSize)
      (cursor name ps) (batches name ps) ∧
    Window (tail qs) (bytes name (ps ++ qs)) (cursor name ps) ∧ (cursor name ps) % 8 = 0 := by
  have h := header ok.1
  have first := (SchemaWriter.suffix name (tail (ps ++ qs))).1
  have aligned : SchemaWriter.cursor name % 8 = 0 := by
    have := (SchemaWriter.numeric name.utf8ByteSize).2.2.1
    unfold SchemaWriter.cursor
    omega
  have pre : PerRecord l entryCap ps := fun rs mem => ok.2 rs (List.mem_append_left qs mem)
  obtain ⟨chain, rest, last⟩ := walk (name := name) h.source pre aligned first
  obtain ⟨_, n, r, e⟩ := observations name ps
  obtain ⟨nb, rb, eb, _⟩ := ok.1
  simp only [List.length_append, rowCount, entryCount, List.map_append, List.sum_append] at nb rb eb
  refine ⟨⟨h, chain, ?_, ?_, ?_⟩, rest, last⟩
  · rw [n]; omega
  · rw [r, rowCount]; omega
  · rw [e, entryCount]; omega

public theorem wire (ok : Fits l entryCap name ps) :
    Wire l (bytes name ps) name (SchemaWriter.size name.utf8ByteSize) (cursor name ps) (batches name ps) := by
  have end_ := cut (ps := ps) (qs := []) (List.append_nil ps ▸ ok)
  simp only [List.append_nil, tail] at end_
  obtain ⟨pre, win, aligned⟩ := end_
  have terminal := win.readEnvelope_at aligned rfl (Arrow.StreamWriter.read_eos l.record.ipc)
  exact ⟨pre, (Arrow.readEnvelope_iff _ _ _ _ pre.header.source).mp terminal, (extent name ps).symm⟩

public theorem continuation (ok : Fits l entryCap name (ps ++ qs)) :
    physical l (bytes name (ps ++ qs)) =
      (records l (bytes name (ps ++ qs)) name ps.length (cursor name ps) (rowCount ps) (entryCount ps)
        (l.record.ipc.batches - ps.length)).map (fun more => (name, batches name ps ++ more)) := by
  obtain ⟨_, n, r, e⟩ := observations name ps
  rw [ToArrow.Ipc.continuation (cut ok).1, n, r, e]

/-- The reader resumed at a cut sees only the remaining batches. -/
public theorem resume (ok : Fits l entryCap name (ps ++ qs)) :
    records l (bytes name (ps ++ qs)) name ps.length (cursor name ps) (rowCount ps) (entryCount ps)
      (l.record.ipc.batches - ps.length) = .ok (placed name (cursor name ps) qs) := by
  have h := (continuation ok).symm.trans (physical_eq (wire ok))
  rw [positions] at h
  cases r : records l (bytes name (ps ++ qs)) name ps.length (cursor name ps) (rowCount ps)
      (entryCount ps) (l.record.ipc.batches - ps.length) with
  | error e => simp [r, Except.map] at h
  | ok bs => simpa [r, Except.map] using h

public theorem typed (ok : Fits l entryCap name ps) (distinct : ToArrow.Admitted ps) :
    ToArrow.Ipc.read l (bytes name ps) = .ok ⟨name, ps, distinct⟩ ∧
      ToArrow.Exact (Logical.events ⟨name, ps, distinct⟩) name ps distinct := by
  have same := (observations name ps).1
  have allowed : ToArrow.Admitted (groups (batches name ps)) := same.symm ▸ distinct
  simpa only [same] using ToArrow.Ipc.admitted (wire ok) allowed

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.StreamWriter
