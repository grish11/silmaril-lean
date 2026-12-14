module

public import Silmaril.Machine.HDD.FileSeq.Defs
import Silmaril.Proofs.Machine.HDD.FileSeq.Read

@[expose] public section
namespace Silmaril.Machine.HDD.FileSeq

theorem length_toList (s : FileSeq) : s.toList.length = s.byteLength := by
  simp [toList, byteLength, List.length_flatMap, File.length_toList]

theorem length_append (a b : FileSeq) : (a ++ b).byteLength = a.byteLength + b.byteLength := by
  change (append a b).byteLength = _
  simp [byteLength, append]

theorem toList_append (a b : FileSeq) : (a ++ b).toList = a.toList ++ b.toList :=
  List.flatMap_append

theorem toList_readFiles (s : FileSeq) (off count : Nat) :
    (readFiles s.files off count).toList = (s.toList.drop off).take count :=
  Proofs.Machine.HDD.FileSeq.read s.files off count

theorem blobBytes (s : FileSeq) : Blob.bytes s = Blob.buffer s.toList := by
  change Blob.buffer (readFiles s.files 0 s.byteLength).toList = _
  rw [toList_readFiles, List.drop_zero, ← length_toList, List.take_length]

instance : Blob.DynSized FileSeq := Blob.DynSized.withLength byteLength fun s => by
  rw [blobBytes]
  exact length_toList s

theorem seq_blob {p : Nat} (f : File p) : Blob.toBlob f.seq = Blob.toBlob f := by
  rw [Blob.toBlob_eq_ofBytes, Blob.toBlob_eq_ofBytes, blobBytes, File.blobBytes]
  simp [File.seq, toList]

theorem segment?_blob (s : FileSeq) (span : Span) :
    (s.segment? span).map Blob.bytes = Blob.segment? span (Blob.bytes s) := by
  rw [segment?, blobBytes, Blob.segment?_buffer, length_toList]
  split <;> simp only [Option.map_some, Option.map_none]
  exact congrArg (fun xs => some (Blob.buffer xs)) (toList_readFiles s _ _)

theorem readBoth {s : FileSeq} {span : Span} {r : KBytes} (h : s.segment? span = some r) :
    Blob.ReadBoth (Blob.segment span) s r := by
  rw [Blob.readBoth_segment_iff, ← segment?_blob, h, Option.map_some]

theorem wf_segment {s : FileSeq} {span : Span} {r : KBytes} (h : s.segment? span = some r) :
    r.wf = true := by
  unfold segment? at h
  split at h <;> cases h
  exact Proofs.Machine.HDD.FileSeq.wf _ _ _

theorem len_segment {s : FileSeq} {span : Span} {r : KBytes} (h : s.segment? span = some r) :
    r.len = span.length := by
  rw [← r.blobLength_eq (wf_segment h), ← Blob.bytes_size]
  exact Blob.segment?_size ((Blob.readBoth_segment_iff _ _ _).mp (readBoth h))

end Silmaril.Machine.HDD.FileSeq
