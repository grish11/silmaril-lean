module

public import Silmaril.Machine.HDD.FileSeq.Defs

public section
namespace Silmaril.Proofs.Machine.HDD.FileSeq

open Silmaril.Machine.HDD Silmaril.Machine.HDD.FileSeq

theorem wf (fs : List (Sigma File)) (off count : Nat) :
    (readFiles fs off count).wf = true := by
  induction fs generalizing off count with
  | nil => rfl
  | cons f fs ih =>
    simp only [readFiles]
    split
    · exact ih _ _
    · split
      · exact File.wf_readRange _ _ _
      · exact KBytes.wf_append (File.wf_readRange _ _ _) (ih _ _)

theorem read (fs : List (Sigma File)) (off count : Nat) :
    (readFiles fs off count).toList =
      ((fs.flatMap fun f => f.2.toList).drop off).take count := by
  induction fs generalizing off count with
  | nil => simp [readFiles, KBytes.empty, KBytes.toList, KBytes.unpack]
  | cons f fs ih =>
    simp only [readFiles, List.flatMap_cons, List.drop_append, List.take_append,
      List.length_drop, File.length_toList]
    split
    next h =>
      rw [List.drop_eq_nil_of_le (by rw [File.length_toList]; exact h)]
      simp [Nat.sub_eq_zero_of_le h, ih]
    next h =>
      split
      next fit => simp [File.toList_readRange, Nat.sub_eq_zero_of_le fit]
      next => simp [KBytes.toList_append, File.toList_readRange, ih,
        show off - f.2.byteLength = 0 by omega]

end Silmaril.Proofs.Machine.HDD.FileSeq
