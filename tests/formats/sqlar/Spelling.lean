module

import Silmaril.Apps.Sqlar.Thms
import Silmaril.Formats.Hive.PartitionPath.Thms
import Silmaril.Formats.Sqlite.Sqlar.Thms

/-! Kernel checks of SQLAR name admission at the depth limit and
for malformed components. The first component has four UTF-8 bytes and
each additional component contributes four bytes including the slash. -/

open Silmaril.Apps.Sqlar Silmaril.Formats.Sqlite.Sqlar
open Silmaril.Formats.Hive.PartitionPath (splitOn_slash_intercalate)

private def deep (n : Nat) := String.intercalate "/" ("🐾" :: List.replicate n "雪")

private theorem deep_size (c : String) (n : Nat) :
    (String.intercalate "/" (c :: List.replicate n "雪")).utf8ByteSize = c.utf8ByteSize + 4 * n := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, String.intercalate_cons_cons,
      String.utf8ByteSize_append, String.utf8ByteSize_append, ih]
    have : "雪".utf8ByteSize = 3 := by decide
    have : "/".utf8ByteSize = 1 := by decide
    omega

private theorem deep_relative (n : Nat) : relative (deep n) ↔ n < 64 := by
  have pad : component "雪" := by simp only [component, String.contains_char_eq]; decide +kernel
  have top : component "🐾" := by simp only [component, String.contains_char_eq]; decide +kernel
  unfold relative deep
  rw [splitOn_slash_intercalate _ _ (by simp), deep_size]
  have : "🐾".utf8ByteSize = 4 := by decide
  simp [top, pad]
  omega

private def dir (k : String) : Row := ⟨k, 0o40700, 0, 0, .null⟩

private theorem at_limit : (∃ m, admit (dir (deep 63)) .directory = .ok m) ∧ Parents.Spelling (deep 63) := by
  have ok := (deep_relative 63).2 (by decide)
  exact ⟨(admit_iff ..).2 (by simp [dir, Valid, represents, ok]), (Parents.admitted_spelling ok).1⟩

private theorem over_limit : ¬∃ m, admit (dir (deep 64)) .directory = .ok m := by
  simp [admit_iff, Valid, dir, deep_relative]

/-- An empty first, last or interior component covers a leading, trailing
or repeated slash. A dot or dot-dot component can also occur anywhere.
The refusal is independent of metadata and payload. -/
private theorem bad_component (r : Row) (content : Content) (first : String) (rest : List String)
    (name : r.name = String.intercalate "/" (first :: rest)) (bad : String)
    (flat : ∀ c ∈ first :: rest, '/' ∉ c.toList)
    (hit : bad ∈ first :: rest) (invalid : bad = "" ∨ bad = "." ∨ bad = "..") :
    ¬∃ m, admit r content = .ok m := by
  rw [admit_iff]
  intro ok
  have allowed := (Parents.admitted_spelling ok.1).2
  rw [name, splitOn_slash_intercalate first rest flat] at allowed
  obtain ⟨ne, dot, parent⟩ := allowed bad hit
  exact invalid.elim ne (fun h => h.elim dot parent)
