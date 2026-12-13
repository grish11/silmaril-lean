module

public import Silmaril.Machine.HDD.Blob.Defs

@[expose] public section
namespace Silmaril.Machine.HDD.File

variable {p : Nat}

theorem fullRange (f : File p) : (f.readRange 0 f.byteLength).toList = f.toList := by
  rw [toList_readRange, List.drop_zero, ← length_toList f, List.take_length]

theorem blobBytes (f : File p) : Blob.bytes f = Blob.buffer f.toList :=
  congrArg Blob.buffer (fullRange f)

theorem toByteAligned_blob (f : File p) : Blob.toBlob f.toByteAligned = Blob.toBlob f :=
  congrArg (Blob.ofBytes ∘ Blob.buffer) ((toBytes_toByteAligned f).trans (fullRange f).symm)

instance : Blob.DynSized (File p) := Blob.DynSized.withLength File.byteLength fun f => by
  rw [blobBytes]
  exact length_toList f

theorem source_eq (f : File p) (i : Nat) :
    PageRead.ByteSource.byte? f i = f.toList[i]? := by
  change (if i < f.byteLength then some (f.readByte i) else none) = _
  rw [readByte_eq, ← length_toList]
  split <;> simp_all

theorem whole_image (f : File p) : Blob.CanonImage (Blob.Window.whole f) (Blob.toBlob f) := by
  rw [Blob.toBlob_eq_ofBytes, blobBytes]
  exact Blob.Window.canonImage_of_exact (length_toList f) (fun i _ => by
    change PageRead.ByteSource.byte? f (0 + i) = _; rw [Nat.zero_add, source_eq])

/-- A certificate about a packed source suffices to identify the entire image. -/
theorem canonImage_of_equiv (f : File p) {src : KBytes}
    (same : f.readRange 0 f.byteLength ≈ src) : Blob.CanonImage f (Blob.toBlob src) := by
  have eq : Blob.bytes f = src.toByteArray := congrArg Blob.buffer same
  rw [show Blob.toBlob src = Blob.ofBytes (Blob.bytes f) from congrArg Blob.ofBytes eq.symm]
  exact Blob.Bytes.spec f

theorem segment?_blob (f : File p) (s : Span) :
    (f.segment? s).map Blob.bytes = Blob.segment? s (Blob.bytes f) := by
  rw [segment?, blobBytes, Blob.segment?_buffer, length_toList]
  split <;> simp only [Option.map_some, Option.map_none]
  exact congrArg (fun xs => some (Blob.buffer xs)) (toList_readRange f _ _)

theorem readBoth_segment {f : File p} {s : Span} {r : KBytes}
    (h : f.segment? s = some r) : Blob.ReadBoth (Blob.segment s) f r := by
  rw [Blob.readBoth_segment_iff, ← segment?_blob, h, Option.map_some]

end Silmaril.Machine.HDD.File
