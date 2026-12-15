module

public import Silmaril.Machine.PomsetRun.While.Thms
public import Silmaril.Semantics.SparcTso.WhilePO.Thms
public import Silmaril.X86.MemoryModel.PomsetRun.Thms

/-! # SC observation of the guarded program-order interpretation -/

public section

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Proofs

open Silmaril.Machine.PomsetRun.While Silmaril.Semantics.SparcTso
open WhilePO SparcTsoSC
open Silmaril.Memory (Event Execution)

universe u

variable {T X V : Type u} [DecidableEq X] {c : Cmd X V}
variable {s t : X → V} {es : List (Event T X V)}

/-- Keep the same instruction word, both heaps and a program-order witness. -/
theorem finishes_iff :
    Finishes scProgram (program c) s es t ↔
      (∃ P ∈ c.ppo, Nonempty (SCLinearization P es)) ∧ Execution Silmaril.Memory.SC.Step s es t := by
  unfold Finishes
  rw [program_eq_ppo]
  simp only [scProgram_iff]
  constructor
  · rintro ⟨P, hp, hl, he⟩; exact ⟨⟨P, hp, hl⟩, he⟩
  · rintro ⟨⟨P, hp, hl⟩, he⟩; exact ⟨P, hp, hl, he⟩

/-- Hiding only the endpoint gives exactly the existing SC trace set. -/
theorem finishes_iff_scRuns :
    (∃ t, Finishes scProgram (program c) s es t) ↔ es ∈ scRuns c s := by
  rw [scRuns_iff, program_eq_ppo]
  constructor
  · rintro ⟨t, P, hp, h⟩; exact ⟨P, hp, t, h⟩
  · rintro ⟨P, hp, t, h⟩; exact ⟨t, P, hp, h⟩

theorem finishes_while_iff (b : BExp X V) :
    Finishes scProgram (program (.whileDo b c)) s es t ↔
      ∃ n, Finishes scProgram (unrollPo b c.ppo n) s es t := by
  change Finishes scProgram (Silmaril.Semantics.Pomset.While.loop b.ppoAt (program c)) s es t ↔ _
  rw [program_eq_ppo, finishes_loop_iff (guard_nonempty b true)]
  simp only [unroll_eq]

/-- The instruction stream must match a full schedule of a member of this
program, and every SC step must hold along the specified heap path. -/
theorem runsForever_iff {a : ℕ → Event T X V} {path : ℕ → X → V} :
    RunsForever scProgram (program c) a path ↔
      (∃ P ∈ c.ppo, ∃ e : ℕ ≃ P.E,
        (∀ i j, P.lt (e i) (e j) → i < j) ∧ (∀ i, P.label (e i) = eventAct (a i))) ∧
      ∀ i, Silmaril.Memory.SC.Step (path i) (a i) (path (i + 1)) := by
  rw [program_eq_ppo]
  constructor
  · rintro ⟨P, hp, e, h⟩; exact ⟨⟨P, hp, e, h.ordered, h.labels⟩, h.steps⟩
  · rintro ⟨⟨P, hp, e, ho, hl⟩, hs⟩; exact ⟨P, hp, e, ho, hl, hs⟩

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Proofs
