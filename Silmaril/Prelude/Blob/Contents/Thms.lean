module

public import Silmaril.Prelude.Blob.Contents.Defs
import Silmaril.Proofs.Prelude.Blob.Contents.Basic

@[expose] public section
namespace Silmaril

theorem Blob.segment?_buffer (s : Span) (xs : List UInt8) :
    Blob.segment? s (Blob.buffer xs) =
      if s.Fits xs.length then some (Blob.buffer ((xs.drop s.start).take s.length)) else none :=
  Proofs.Blob.Contents.segment_buffer s xs

theorem Blob.bytes_list (xs : List UInt8) : Blob.bytes xs = Blob.buffer xs :=
  Proofs.Blob.Contents.bytes_list xs

namespace KBytes

theorem toBlob_append (a b : KBytes) : Blob.toBlob (a ++ b) = Blob.append (Blob.toBlob a) (Blob.toBlob b) :=
  Proofs.Blob.Contents.append a b

theorem length_contents (t : KBytes) : t.toList.length = t.contentsLength := by
  induction t <;> simp_all [toList, contentsLength, length_unpack]

instance : Blob.DynSized KBytes := Blob.DynSized.withLength contentsLength length_contents

theorem blobLength_eq (t : KBytes) (ht : t.wf = true) : Blob.byteLength t = t.len :=
  (length_contents t).symm.trans (length_toList t ht)

theorem blobValEq_iff (a b : KBytes) : Blob.ValEq a b ↔ a ≈ b :=
  (Blob.valEq_iff_bytes_eq a b).trans
    ⟨congrArg (fun x : ByteArray => x.data.toList), congrArg Blob.buffer⟩

instance : Image.Agrees Blob KBytes where
  respects _ _ h := ((blobValEq_iff _ _).2 h).2.2
  reflects _ _ h := (blobValEq_iff _ _).1 (valEq_iff_imageEq.mpr h)

theorem sliceSpan?_blob (t : KBytes) (ht : t.wf = true) (s : Span) :
    (t.sliceSpan? s).map Blob.bytes = Blob.segment? s (Blob.bytes t) :=
  Proofs.Blob.Contents.slice t ht s

theorem readBoth_slice {t r : KBytes} (ht : t.wf = true) {s : Span}
    (h : t.sliceSpan? s = some r) : Blob.ReadBoth (Blob.segment s) t r := by
  rw [Blob.readBoth_segment_iff, ← sliceSpan?_blob _ ht, h, Option.map_some]

end KBytes
end Silmaril
