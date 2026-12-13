module

public import Silmaril.Apps.Sqlar.Parents
import Silmaril.Formats.Hive.PartitionPath.Thms

/-! Split the character list, then use the public inverse for the legacy
string splitter to identify its exact components. Empty segments survive
splitting. SQLAR admission rules them out. -/

public section
namespace Silmaril.Proofs.Apps.Sqlar.Parents
open Silmaril.Formats.Sqlite.Sqlar Silmaril.Apps.Sqlar.Parents
open Silmaril.Formats.Hive.PartitionPath (splitOn_slash_intercalate)

private theorem slash_free (xs : List Char) : ∀ part ∈ xs.splitOn '/', '/' ∉ part := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨p, ps, h⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil '/' cs)
    rw [List.splitOn_cons_eq_ite_modifyHead, h]
    simp only [h, List.forall_mem_cons] at ih
    by_cases eq : c = '/'
    · simpa [eq] using ih
    · simpa [eq, Ne.symm eq] using ih

private theorem spelling (k : String) : Spelling k := by
  let parts := (k.toList.splitOn '/').map String.ofList
  have nonempty : parts ≠ [] := by simp [parts]
  have joined : String.intercalate "/" parts = k := by
    apply String.toList_injective
    simp [parts, String.toList_intercalate, List.map_map, Function.comp_def]
  have safe : ∀ s ∈ parts, '/' ∉ s.toList := by
    intro s hs
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.mp hs
    simpa using slash_free k.toList cs hcs
  have legacy : k.splitOn "/" = parts := by
    rw [← joined]
    obtain ⟨x, xs, h⟩ := List.exists_cons_of_ne_nil nonempty
    rw [h] at safe ⊢
    exact splitOn_slash_intercalate x xs safe
  unfold Spelling
  rw [legacy]
  exact ⟨nonempty, joined, safe⟩

theorem admitted_spelling {name : String} (h : relative name) :
    Spelling name ∧ ∀ c ∈ name.splitOn "/", c ≠ "" ∧ c ≠ "." ∧ c ≠ ".." := by
  refine ⟨spelling name, fun c hc => ?_⟩
  simp only [relative, Bool.and_eq_true, List.all_eq_true] at h
  have valid := h.2 c hc
  simp [component, and_assoc] at valid
  exact ⟨valid.1, valid.2.1, valid.2.2.1⟩

end Silmaril.Proofs.Apps.Sqlar.Parents
