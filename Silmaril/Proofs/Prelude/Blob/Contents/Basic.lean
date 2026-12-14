module

public import Silmaril.Prelude.Blob.Contents.Defs
import Init.Data.ByteArray.Lemmas

public section
namespace Silmaril.Proofs.Blob.Contents

open Silmaril.Blob

theorem segment_buffer (s : Span) (xs : List UInt8) :
    segment? s (buffer xs) =
      if s.Fits xs.length then some (buffer ((xs.drop s.start).take s.length)) else none := by
  unfold segment?
  change (if s.Fits xs.length then _ else _) = _
  split
  · congr 1
    apply ByteArray.ext
    apply Array.ext'
    simp [ByteArray.data_extract, List.extract_eq_take_drop, Span.stop, buffer]
  · rfl

theorem bytes_list (xs : List UInt8) : bytes xs = buffer xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change uint8Bytes b ++ bytes bs = buffer (b :: bs)
    rw [ih]
    apply ByteArray.ext
    apply Array.ext'
    rw [ByteArray.toList_data_append]
    rfl

theorem append (a b : KBytes) : toBlob (a ++ b) = Blob.append (toBlob a) (toBlob b) := by
  change ofBytes _ = Blob.append (ofBytes a.toByteArray) (ofBytes b.toByteArray)
  rw [append_ofBytes]
  apply congrArg ofBytes
  apply ByteArray.ext
  apply Array.ext'
  rw [ByteArray.toList_data_append]
  rfl

theorem slice (t : KBytes) (ht : t.wf = true) (s : Span) :
    (t.sliceSpan? s).map KBytes.toByteArray = segment? s t.toByteArray := by
  change _ = segment? s (buffer t.toList)
  rw [segment_buffer, KBytes.length_toList t ht, KBytes.sliceSpan?]
  split
  · rename_i h
    simp only [Option.map_some, KBytes.toByteArray, KBytes.toList_slice t _ _ ht h]
  · rfl

end Silmaril.Proofs.Blob.Contents
