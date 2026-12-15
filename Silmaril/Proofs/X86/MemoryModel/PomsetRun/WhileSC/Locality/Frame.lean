module

public import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Thms

/-! # Locality on a chosen SC word or stream -/

public section

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Locality.Proofs

open Silmaril.Machine.PomsetRun.While Silmaril.Semantics.SparcTso
open SparcTsoSC WhilePO Silmaril.Memory

universe u

variable {T X V : Type u} [DecidableEq X] {c : Cmd X V} {x : X}
variable {s t : X → V} {es : List (Event T X V)} {a : ℕ → Event T X V} {path : ℕ → X → V}

private theorem step_preserves {e : Event T X V} (h : SC.Step s e t)
    (hw : ¬ (eventAct e).IsWriteTo x) : t x = s x := by
  cases h with
  | load | fence => rfl
  | store => exact SC.store_frame (Ne.symm hw) _ _

private theorem step_update {e : Event T X V} (h : SC.Step s e t)
    (hw : ¬ (eventAct e).IsWriteTo x) (hr : ∀ v, eventAct e ≠ .read x v) (z : V) :
    SC.Step (Function.update s x z) e (Function.update t x z) := by
  cases h with
  | load tid y =>
    have hy : y ≠ x := fun h => hr (s y) (by rw [h]; rfl)
    simpa only [Function.update_of_ne hy] using SC.Step.load (Function.update s x z) tid y
  | store tid y w =>
    rw [Function.update_comm (show y ≠ x from hw)]
    exact .store _ _ _ _
  | fence => exact .fence _ _

/-- Reads need not be excluded for value preservation. -/
theorem finishes_preserves (h : Finishes scProgram (program c) s es t)
    (hw : ∀ e ∈ es, ¬ (eventAct e).IsWriteTo x) : t x = s x := by
  have r := (finishes_iff.mp h).2
  clear h
  induction r with
  | nil => rfl
  | cons h _ ih =>
    exact (ih (fun e he => hw e (.tail _ he))).trans (step_preserves h (hw _ (.head _)))

theorem runsForever_preserves (h : RunsForever scProgram (program c) a path)
    (hw : ∀ i, ¬ (eventAct (a i)).IsWriteTo x) (n : ℕ) : path n x = path 0 x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (step_preserves ((runsForever_iff.mp h).2 n) (hw n)).trans ih

/-- Changing an unaccessed cell transports the run with the same word. -/
theorem finishes_update (h : Finishes scProgram (program c) s es t)
    (hw : ∀ e ∈ es, ¬ (eventAct e).IsWriteTo x) (hr : ∀ e ∈ es, ∀ v, eventAct e ≠ .read x v)
    (z : V) : Finishes scProgram (program c) (Function.update s x z) es (Function.update t x z) := by
  obtain ⟨l, r⟩ := finishes_iff.mp h
  refine finishes_iff.mpr ⟨l, ?_⟩
  clear h l
  induction r with
  | nil => exact .nil _
  | cons h _ ih =>
    exact .cons (step_update h (hw _ (.head _)) (hr _ (.head _)) z)
      (ih (fun e he => hw e (.tail _ he)) (fun e he => hr e (.tail _ he)))

/-- The same schedule works after updating the cell at every state. -/
theorem runsForever_update (h : RunsForever scProgram (program c) a path)
    (hw : ∀ i, ¬ (eventAct (a i)).IsWriteTo x) (hr : ∀ i v, eventAct (a i) ≠ .read x v)
    (z : V) : RunsForever scProgram (program c) a (fun i => Function.update (path i) x z) := by
  obtain ⟨l, hs⟩ := runsForever_iff.mp h
  exact runsForever_iff.mpr ⟨l, fun i => step_update (hs i) (hw i) (hr i) z⟩

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Locality.Proofs
