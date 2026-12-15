module

public import Silmaril.Prelude.Unicode.Defs
import Init.Data.String.Basic
import Init.Data.ByteArray.Lemmas

public section
namespace Silmaril.Proofs.Prelude.Unicode

open Blob
variable {C : Type} [Blob.Image C] [Bytes C] {wrap : Char → C}

theorem sequence_append (xs ys : List C) :
    sequenceBytes (xs ++ ys) = sequenceBytes xs ++ sequenceBytes ys := by
  induction xs with
  | nil => exact ByteArray.empty_append.symm
  | cons x xs ih =>
    change bytes x ++ sequenceBytes (xs ++ ys) = (bytes x ++ sequenceBytes xs) ++ sequenceBytes ys
    rw [ih, ByteArray.append_assoc]

theorem text_append (s t : EncodedString wrap) : bytes (s ++ t) = bytes s ++ bytes t := by
  change sequenceBytes ((s.text ++ t.text).toList.map wrap) = _
  rw [String.toList_append, List.map_append, sequence_append]
  rfl

theorem sequence_size [DynSized C] (xs : List C) :
    (sequenceBytes xs).size = (xs.map byteLength).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (bytes x ++ sequenceBytes xs).size = _
    rw [ByteArray.size_append, bytes_size, ih, List.map_cons, List.sum_cons]

theorem text_prefix [PrefixFree C] (s : EncodedString wrap) (h : s.text ≠ "") :
    ∃ n, UniquePrefix C s n := by
  obtain ⟨c, cs, eq⟩ := List.exists_cons_of_ne_nil (fun e => h (String.toList_eq_nil_iff.1 e))
  have enc : sequenceBytes (wrap c :: cs.map wrap) = bytes s := by
    change _ = sequenceBytes (s.text.toList.map wrap)
    rw [eq, List.map_cons]
  exact ⟨_, (uniquePrefix_sequenceBytes (wrap c) (cs.map wrap)).transfer (congrArg ofBytes enc)⟩

end Silmaril.Proofs.Prelude.Unicode
