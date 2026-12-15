module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Wire
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Bytes
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Metadata
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.RecordWriter.Emission
import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.BodyWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
open Feather.V2.MapInt32 (Row FrameAt RowsAt)
open Arrow.StreamWriter (Window envelopeBytes)

variable {rs : List Row} {s : KBytes} {pos entryCap : Nat} {l : Arrow.ListInt32.Stream.Limits}

public theorem frame_extent (rs : List Row) :
    (frame rs).wf = true ∧ (frame rs).len = 288 + length rs ∧
      8 ≤ length rs ∧ length rs % 8 = 0 := by
  obtain ⟨mw, ml⟩ := extent (BodyWriter.layout rs) (length rs)
  obtain ⟨bw, aligned, bl⟩ := BodyWriter.extent (rs := rs)
  change _ = length rs at bl
  have positive : 0 < length rs := by unfold length BodyWriter.size BodyWriter.padded; omega
  refine ⟨KBytes.wf_append rfl (KBytes.wf_append mw bw), ?_, by omega, by omega⟩
  rw [frame, len_append, len_append, ml, bl, show (envelopeBytes 280).len = 8 from rfl]
  omega

private theorem inside {p : KBytes} (w : Window p s pos) : pos + p.len ≤ s.len := by
  induction w with
  | self => simp
  | left _ _ ih => rw [len_append]; omega
  | right _ _ ih => rw [len_append]; omega

public theorem slices (w : Window (frame rs) s pos) :
    (s.slice (pos + 8) 280).toList = (metadata (BodyWriter.layout rs) (length rs)).toList ∧
      (s.slice (pos + 288) (length rs)).toList = (BodyWriter.body rs).toList ∧
      pos + 288 + length rs ≤ s.len := by
  obtain ⟨mw, ml⟩ := extent (BodyWriter.layout rs) (length rs)
  obtain ⟨bw, _, bl⟩ := BodyWriter.extent (rs := rs)
  change _ = length rs at bl
  obtain ⟨_, fl, positive, _⟩ := frame_extent rs
  have bound := inside w
  refine ⟨?_, ?_, by omega⟩
  · rw [w.slice _ _ (by omega), frame, ← ml, Arrow.StreamWriter.metadataWindow (by omega)]
    exact (whole _ mw).2
  · rw [w.slice _ _ (by omega)]
    have eq := Arrow.StreamWriter.bodyWindow (metadata := metadata (BodyWriter.layout rs) (length rs))
      (body := BodyWriter.body rs) (by omega)
    rw [ml] at eq
    exact (congrArg KBytes.toList (by simpa [frame, bl] using eq)).trans (whole _ bw).2

public theorem witnesses (ok : Fits l.ipc entryCap rs.length (BodyWriter.entries rs).length)
    (wf : s.wf = true) (aligned : pos % 8 = 0) (w : Window (frame rs) s pos) :
    Nonempty (FrameAt l s pos 280 (length rs) (BodyWriter.layout rs)) ∧
      RowsAt (BodyWriter.layout rs) (s.slice (pos + 288) (length rs)) rs := by
  obtain ⟨metaBytes, bodyBytes, bound⟩ := slices w
  obtain ⟨fw, _, _, padded⟩ := frame_extent rs
  have cap := domain ok
  have limited : MetadataFits {l.ipc with fields := min 4 l.ipc.fields} (BodyWriter.layout rs) (length rs) :=
    ⟨cap.metadata, Nat.le_min.mpr ⟨by decide, cap.fields⟩, cap.rows, cap.body, cap.nodes, cap.buffers⟩
  obtain ⟨m, _⟩ := original limited (KBytes.wf_slice _ _ _ wf (by omega)) metaBytes
  have env := (Arrow.StreamWriter.emitFrame_exact (shared ok)).2.2.1
  have at_ := w.readEnvelope_at aligned fw env
  refine ⟨⟨⟨wf, (Arrow.readEnvelope_iff _ _ _ _ wf).mp at_, m, by omega, padded, ok.1.2.2.2.2.2, bound⟩⟩,
    BodyWriter.rows ok.1.2.1 (KBytes.wf_slice _ _ _ wf bound) bodyBytes⟩

private theorem placed (mid : KBytes) (wf : mid.wf = true) (before after : KBytes)
    (hw : before.wf = true) (tw : after.wf = true) :
    let s := before ++ (mid ++ after)
    let stop := before.len + mid.len
    s.wf = true ∧ Window mid s before.len ∧ Window after s stop ∧
      s.len = stop + after.len ∧ s.toList.take before.len = before.toList ∧ s.toList.drop stop = after.toList := by
  dsimp only
  refine ⟨KBytes.wf_append hw (KBytes.wf_append wf tw), .right before (.left .self after),
    .right before (.right _ .self), by rw [len_append, len_append, Nat.add_assoc], ?_, ?_⟩
  · rw [KBytes.toList_append, ← KBytes.length_toList _ hw]
    simp
  · rw [KBytes.toList_append, KBytes.toList_append, ← KBytes.length_toList _ hw,
      ← KBytes.length_toList _ wf, ← List.drop_drop]
    simp

public theorem placement (before after : KBytes) (rs : List Row) (hw : before.wf = true) (tw : after.wf = true) :
    let s := before ++ (frame rs ++ after)
    let stop := before.len + 288 + length rs
    s.wf = true ∧ Window (frame rs) s before.len ∧ Window after s stop ∧
      s.len = stop + after.len ∧ s.toList.take before.len = before.toList ∧ s.toList.drop stop = after.toList := by
  obtain ⟨wf, size, _⟩ := frame_extent rs
  simpa only [size, Nat.add_assoc] using placed (frame rs) wf before after hw tw

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.RecordWriter
