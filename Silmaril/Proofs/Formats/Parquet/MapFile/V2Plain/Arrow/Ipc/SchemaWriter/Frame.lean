module

public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Defs
public import Silmaril.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.Wire
public import Silmaril.Formats.Arrow.StreamWriter.Window.Defs
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Bytes
import Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.Arrow.Ipc.SchemaWriter.Schema
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter

open Silmaril.Formats Parquet.MapFile.V2Plain.ToArrow.Ipc Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter
open Arrow.StreamWriter (envelopeBytes eos Window)

variable {l : Caps} {n trailing : Nat} {name : String} {tail : KBytes}

public theorem numeric (n : Nat) :
    317 + n ≤ size n ∧ size n < 317 + n + 8 ∧ size n % 8 = 0 ∧
      (size n < 2^31 ↔ n ≤ 2^31 - 8 - 317) := by
  unfold size Arrow.Writer.padding
  omega

public theorem check_iff : check l n trailing = .ok () ↔ Fits l n trailing := by
  unfold check Fits
  grind

public theorem prepend_ok (ok : Fits l name.utf8ByteSize tail.len) (wf : tail.wf = true) :
    prepend l name tail = .ok (frame name tail) := by
  simp [prepend, check_iff.mpr ok, wf, bind, Except.bind, pure, Except.pure]

public theorem prepend_iff {output : KBytes} :
    prepend l name tail = .ok output ↔
      Fits l name.utf8ByteSize tail.len ∧ tail.wf = true ∧ output = frame name tail := by
  constructor
  · intro h
    cases checked : check l name.utf8ByteSize tail.len with
    | error e => simp [prepend, checked, bind, Except.bind] at h
    | ok u =>
      cases u
      have ok := check_iff.mp checked
      cases wf : tail.wf with
      | false => simp [prepend, checked, wf, bind, Except.bind] at h
      | true => exact ⟨ok, rfl, Except.ok.inj (h.symm.trans (prepend_ok ok wf))⟩
  · rintro ⟨ok, wf, rfl⟩
    exact prepend_ok ok wf

public theorem suffix (name : String) (tail : KBytes) :
    Window tail (frame name tail) (cursor name) ∧
      (frame name tail).len = cursor name + tail.len ∧
      (frame name tail).toList.drop (cursor name) = tail.toList := by
  let head := envelopeBytes (size name.utf8ByteSize)
  have hl : head.len = 8 := rfl
  have hw : head.wf = true := rfl
  obtain ⟨mw, ml⟩ := extent name
  have cur : cursor name = head.len + (metadata name).len := by rw [hl, ml]; rfl
  rw [cur]
  change Window tail (head ++ (metadata name ++ tail)) _ ∧
    (head ++ (metadata name ++ tail)).len = _ ∧ (head ++ (metadata name ++ tail)).toList.drop _ = _
  refine ⟨.right head (.right _ .self), by rw [len, len, Nat.add_assoc], ?_⟩
  rw [KBytes.toList_append, KBytes.toList_append, ← KBytes.length_toList _ hw,
    ← KBytes.length_toList _ mw, ← List.drop_drop]
  simp

public theorem header (ok : Fits l name.utf8ByteSize tail.len) (wf : tail.wf = true) :
    Header l (frame name tail) name (size name.utf8ByteSize) := by
  obtain ⟨mw, ml⟩ := extent name
  have range_ := numeric name.utf8ByteSize
  have positive : 0 < size name.utf8ByteSize := by omega
  have source : (frame name tail).wf = true := KBytes.wf_append rfl (KBytes.wf_append mw wf)
  have env := Arrow.StreamWriter.readEnvelope_of_metadata (tail := metadata name ++ tail)
    positive ok.2.1 range_.2.2.1 ok.2.2.1 (by rw [len, ml]; omega)
  refine ⟨source, ?_, (Arrow.readEnvelope_iff _ _ _ _ source).mp env, ?_, ?_⟩
  · rw [(suffix name tail).2.1]
    exact ok.2.2.2.2
  · unfold frame
    rw [← ml, Arrow.StreamWriter.metadataWindow (by omega)]
    apply schema ok (KBytes.wf_slice _ _ _ mw (by omega))
    rw [KBytes.toList_slice _ _ _ mw (by omega), List.drop_zero, ← KBytes.length_toList _ mw, List.take_length]
  · intro empty
    have := ok.1
    simp [empty] at this

public theorem schema_only (ok : Fits l name.utf8ByteSize 8) :
    Wire l (frame name eos) name (size name.utf8ByteSize) (cursor name) [] := by
  have h := header (tail := eos) ok rfl
  obtain ⟨win, exactLen, _⟩ := suffix name eos
  have aligned : cursor name % 8 = 0 := by unfold cursor; have := numeric name.utf8ByteSize; omega
  have terminal := Arrow.StreamWriter.Window.readEnvelope_at win aligned rfl (Arrow.StreamWriter.read_eos l.record.ipc)
  exact ⟨⟨h, .nil _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
    (Arrow.readEnvelope_iff _ _ _ _ h.source).mp terminal, exactLen.symm⟩

end Silmaril.Proofs.Formats.Parquet.MapFile.V2Plain.ToArrow.Ipc.SchemaWriter
