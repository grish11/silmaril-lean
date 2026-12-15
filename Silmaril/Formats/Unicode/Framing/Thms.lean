module

public import Silmaril.Prelude.Unicode.Thms
public import Silmaril.Formats.Unicode.UTF16.Thms
public import Silmaril.Formats.Unicode.UTF32.Thms
import Silmaril.Proofs.Formats.Unicode.Framing.Agreement

/-! # Agreement with strict Unicode encoding schemes -/

public section
namespace Silmaril.Formats.Unicode

private theorem image_bytes {S : Type} [Blob.Image S] [Blob.Bytes S] (s : S) (bs : List UInt8) :
    Blob.IsImage s (Blob.ofBytes bs.toByteArray) ↔ bs.toByteArray = Blob.bytes s :=
  ((Blob.Bytes.spec s).iff_eq _).trans Blob.ofBytes_inj

theorem UTF16.blob_bytes_eq (cs : List Char) :
    Blob.bytes (cs.map Blob.UTF16.mk) = (UTF16.encodeBytes .little cs).toByteArray :=
  Proofs.Formats.Unicode.Framing.text16 cs

theorem UTF16.string_bytes_eq (s : Blob.UTF16LEString) :
    Blob.bytes s = (UTF16.encodeBytes .little s.text.toList).toByteArray :=
  UTF16.blob_bytes_eq s.text.toList

theorem UTF16.list_image_iff (cs : List Char) (bs : List UInt8) :
    Blob.IsImage (cs.map Blob.UTF16.mk) (Blob.ofBytes bs.toByteArray) ↔
      UTF16.decodeBytes .little bs = some cs := by
  rw [image_bytes, UTF16.blob_bytes_eq, UTF16.decodeBytes_eq_some_iff, List.toByteArray_inj]

theorem UTF16.string_image_iff (s : Blob.UTF16LEString) (bs : List UInt8) :
    Blob.IsImage s (Blob.ofBytes bs.toByteArray) ↔ UTF16.decodeBytes .little bs = some s.text.toList := by
  rw [image_bytes, UTF16.string_bytes_eq, UTF16.decodeBytes_eq_some_iff, List.toByteArray_inj]

theorem UTF16.scalar_image_iff (c : Char) (bs : List UInt8) :
    Blob.IsImage (Blob.UTF16.mk c) (Blob.ofBytes bs.toByteArray) ↔
      UTF16.decodeBytes .little bs = some [c] := by
  rw [← UTF16.list_image_iff, image_bytes, image_bytes]
  change _ ↔ bs.toByteArray = Blob.bytes (Blob.UTF16.mk c) ++ ByteArray.empty
  rw [ByteArray.append_empty]

theorem UTF16BE.blob_bytes_eq (cs : List Char) :
    Blob.bytes (cs.map Blob.UTF16BE.mk) = (UTF16.encodeBytes .big cs).toByteArray :=
  Proofs.Formats.Unicode.Framing.text16be cs

theorem UTF16BE.string_bytes_eq (s : Blob.UTF16BEString) :
    Blob.bytes s = (UTF16.encodeBytes .big s.text.toList).toByteArray :=
  UTF16BE.blob_bytes_eq s.text.toList

theorem UTF16BE.list_image_iff (cs : List Char) (bs : List UInt8) :
    Blob.IsImage (cs.map Blob.UTF16BE.mk) (Blob.ofBytes bs.toByteArray) ↔
      UTF16.decodeBytes .big bs = some cs := by
  rw [image_bytes, UTF16BE.blob_bytes_eq, UTF16.decodeBytes_eq_some_iff, List.toByteArray_inj]

theorem UTF16BE.string_image_iff (s : Blob.UTF16BEString) (bs : List UInt8) :
    Blob.IsImage s (Blob.ofBytes bs.toByteArray) ↔ UTF16.decodeBytes .big bs = some s.text.toList := by
  rw [image_bytes, UTF16BE.string_bytes_eq, UTF16.decodeBytes_eq_some_iff, List.toByteArray_inj]

theorem UTF16BE.scalar_image_iff (c : Char) (bs : List UInt8) :
    Blob.IsImage (Blob.UTF16BE.mk c) (Blob.ofBytes bs.toByteArray) ↔
      UTF16.decodeBytes .big bs = some [c] := by
  rw [← UTF16BE.list_image_iff, image_bytes, image_bytes]
  change _ ↔ bs.toByteArray = Blob.bytes (Blob.UTF16BE.mk c) ++ ByteArray.empty
  rw [ByteArray.append_empty]

theorem UTF32.blob_bytes_eq (cs : List Char) :
    Blob.bytes (cs.map Blob.UTF32.mk) = (UTF32.encodeBytes .little cs).toByteArray :=
  Proofs.Formats.Unicode.Framing.text32 cs

theorem UTF32.string_bytes_eq (s : Blob.UTF32LEString) :
    Blob.bytes s = (UTF32.encodeBytes .little s.text.toList).toByteArray :=
  UTF32.blob_bytes_eq s.text.toList

theorem UTF32.list_image_iff (cs : List Char) (bs : List UInt8) :
    Blob.IsImage (cs.map Blob.UTF32.mk) (Blob.ofBytes bs.toByteArray) ↔
      UTF32.decodeBytes .little bs = some cs := by
  rw [image_bytes, UTF32.blob_bytes_eq, UTF32.decodeBytes_eq_some_iff, List.toByteArray_inj]

/-- Plain character lists use the same strict scalar sequence as UTF-32LE. -/
theorem UTF32.char_list_image_iff (cs : List Char) (bs : List UInt8) :
    Blob.IsImage cs (Blob.ofBytes bs.toByteArray) ↔ UTF32.decodeBytes .little bs = some cs := by
  rw [← UTF32.list_image_iff, image_bytes, image_bytes, Blob.char_list_bytes]

theorem UTF32.string_image_iff (s : Blob.UTF32LEString) (bs : List UInt8) :
    Blob.IsImage s (Blob.ofBytes bs.toByteArray) ↔ UTF32.decodeBytes .little bs = some s.text.toList := by
  rw [image_bytes, UTF32.string_bytes_eq, UTF32.decodeBytes_eq_some_iff, List.toByteArray_inj]

theorem UTF32.scalar_image_iff (c : Char) (bs : List UInt8) :
    Blob.IsImage (Blob.UTF32.mk c) (Blob.ofBytes bs.toByteArray) ↔
      UTF32.decodeBytes .little bs = some [c] := by
  rw [← UTF32.list_image_iff, image_bytes, image_bytes]
  change _ ↔ bs.toByteArray = Blob.bytes (Blob.UTF32.mk c) ++ ByteArray.empty
  rw [ByteArray.append_empty]

theorem UTF32BE.blob_bytes_eq (cs : List Char) :
    Blob.bytes (cs.map Blob.UTF32BE.mk) = (UTF32.encodeBytes .big cs).toByteArray :=
  Proofs.Formats.Unicode.Framing.text32be cs

theorem UTF32BE.string_bytes_eq (s : Blob.UTF32BEString) :
    Blob.bytes s = (UTF32.encodeBytes .big s.text.toList).toByteArray :=
  UTF32BE.blob_bytes_eq s.text.toList

theorem UTF32BE.list_image_iff (cs : List Char) (bs : List UInt8) :
    Blob.IsImage (cs.map Blob.UTF32BE.mk) (Blob.ofBytes bs.toByteArray) ↔
      UTF32.decodeBytes .big bs = some cs := by
  rw [image_bytes, UTF32BE.blob_bytes_eq, UTF32.decodeBytes_eq_some_iff, List.toByteArray_inj]

theorem UTF32BE.string_image_iff (s : Blob.UTF32BEString) (bs : List UInt8) :
    Blob.IsImage s (Blob.ofBytes bs.toByteArray) ↔ UTF32.decodeBytes .big bs = some s.text.toList := by
  rw [image_bytes, UTF32BE.string_bytes_eq, UTF32.decodeBytes_eq_some_iff, List.toByteArray_inj]

theorem UTF32BE.scalar_image_iff (c : Char) (bs : List UInt8) :
    Blob.IsImage (Blob.UTF32BE.mk c) (Blob.ofBytes bs.toByteArray) ↔
      UTF32.decodeBytes .big bs = some [c] := by
  rw [← UTF32BE.list_image_iff, image_bytes, image_bytes]
  change _ ↔ bs.toByteArray = Blob.bytes (Blob.UTF32BE.mk c) ++ ByteArray.empty
  rw [ByteArray.append_empty]

end Silmaril.Formats.Unicode
