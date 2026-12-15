module

public import Silmaril.Wasm.Wax.Full.Compile.ImportSchedule.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule

open Silmaril.Wasm.Wax.Full Target Silmaril.Wasm.Wax.Full.ImportSchedule

theorem layout_idempotent (fs : List Text.ModuleField) : layout (layout fs) = layout fs := by
  unfold layout
  rw [List.flatMap_assoc]
  congr 1
  funext f
  cases f <;> simp [declarations, List.flatMap_map, ← List.map_eq_flatMap]

private theorem private_step (env : Resolve.Env) (acc : Cursor) {f g : Text.ModuleField}
    (h : f ∈ declarations g) :
    ∃ counts, advance env acc f = .ok (acc.1, counts) := by
  cases g <;> simp only [declarations, List.mem_singleton, List.mem_map, List.not_mem_nil] at h
  case importGroup1 => obtain ⟨⟨_, _, _⟩, _, rfl⟩ := h; exact ⟨_, rfl⟩
  case importGroup2 => obtain ⟨_, _, rfl⟩ := h; exact ⟨_, rfl⟩
  all_goals subst f; exact ⟨_, rfl⟩

private theorem private_scan (env : Resolve.Env) (acc : Cursor) (fs : List Text.ModuleField)
    (h : ∀ f ∈ fs, ∃ g, f ∈ declarations g) :
    ∃ counts, fs.foldlM (advance env) acc = .ok (acc.1, counts) := by
  induction fs generalizing acc with
  | nil => exact ⟨_, rfl⟩
  | cons f fs ih =>
    obtain ⟨g, hg⟩ := h f (by simp)
    obtain ⟨i, hi⟩ := private_step env acc hg
    rw [List.foldlM_cons, hi]
    exact ih (acc.1, i) (fun a ha => h a (List.mem_cons_of_mem f ha))

theorem scheduled_append_layout (env : Resolve.Env) (pre post : List Text.ModuleField)
    (es : List Target.Export) :
    Scheduled env (pre ++ layout post) es ↔ Scheduled env pre es := by
  unfold Scheduled
  rw [List.foldlM_append]
  cases pre.foldlM (advance env) ([], []) with
  | error e => simp [bind, Except.bind]
  | ok c =>
    obtain ⟨i, hi⟩ := private_scan env c (layout post) (by
      intro f hf
      obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hf
      exact ⟨g, hg⟩)
    rcases c with ⟨names, counts⟩
    simp [bind, Except.bind, hi]

end Silmaril.Proofs.Wasm.Wax.Full.ImportSchedule
