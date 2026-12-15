module

public import Silmaril.Semantics.SparcTso.WhilePO.Shared.Thms
public import Silmaril.X86.MemoryModel.BrookesSC.While.Thms
public import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Thms

/-! # SC observations of shared assignment-only parallel WHILE -/

public section

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Shared

open Silmaril.Semantics.While (PProgram)
open Silmaril.Semantics.While.SparcTso (toCmd)
open Silmaril.Semantics.SparcTso.WhilePO.Shared (program program_eq)
open Silmaril.Machine.PomsetRun.While
open SparcTsoSC
open Silmaril.Memory (Event Execution)

universe u

variable {T X V : Type u} [DecidableEq X] {p : PProgram X V Empty}
variable {s t : X → V} {es : List (Event T X V)}

theorem finishes_iff :
    Finishes scProgram (program p) s es t ↔
      (∃ P ∈ (toCmd p).ppo, Nonempty (SCLinearization P es)) ∧
        Execution Silmaril.Memory.SC.Step s es t := by
  rw [program_eq, WhileSC.finishes_iff]

/-- The program licenses this particular word, and its Brookes interpretation
completes contiguously between the two specified heaps. -/
theorem finishes_iff_word_completes [DecidableEq T] :
    Finishes scProgram (program p) s es t ↔
      (∃ P ∈ (toCmd p).ppo, Nonempty (SCLinearization P es)) ∧
        (Silmaril.Semantics.Brookes.Word.eval BrookesSC.While.scLetter es).completes
          (BrookesSC.storeOf s) (BrookesSC.storeOf t) () := by
  rw [finishes_iff, BrookesSC.While.execution_iff_word_completes]

theorem finishes_iff_scRuns :
    (∃ t, Finishes scProgram (program p) s es t) ↔ es ∈ scRuns (toCmd p) s := by
  rw [program_eq, WhileSC.finishes_iff_scRuns]

/-- The same instruction stream and heap path work in both presentations. -/
theorem runsForever_iff {a : ℕ → Event T X V} {path : ℕ → X → V} :
    RunsForever scProgram (program p) a path ↔
      (∃ P ∈ (toCmd p).ppo, ∃ e : ℕ ≃ P.E,
        (∀ i j, P.lt (e i) (e j) → i < j) ∧ (∀ i, P.label (e i) = eventAct (a i))) ∧
      ∀ i, Silmaril.Memory.SC.Step (path i) (a i) (path (i + 1)) := by
  rw [program_eq, WhileSC.runsForever_iff]

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Shared
