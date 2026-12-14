module

public import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Thms
import Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Locality.Frame

/-! # Locality on a chosen SC word or stream -/

public section

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Locality

open Silmaril.Machine.PomsetRun.While Silmaril.Semantics.SparcTso
open SparcTsoSC WhilePO Silmaril.Memory

universe u

variable {T X V : Type u} [DecidableEq X] {c : Cmd X V} {x : X}
variable {s t : X → V} {es : List (Event T X V)} {a : ℕ → Event T X V} {path : ℕ → X → V}

/-- Reads need not be excluded for value preservation. -/
theorem finishes_preserves (h : Finishes scProgram (program c) s es t)
    (hw : ∀ e ∈ es, ¬ (eventAct e).IsWriteTo x) : t x = s x :=
  Proofs.finishes_preserves h hw

theorem runsForever_preserves (h : RunsForever scProgram (program c) a path)
    (hw : ∀ i, ¬ (eventAct (a i)).IsWriteTo x) (n : ℕ) : path n x = path 0 x :=
  Proofs.runsForever_preserves h hw n

/-- Changing an unaccessed cell transports the run with the same word. -/
theorem finishes_update (h : Finishes scProgram (program c) s es t)
    (hw : ∀ e ∈ es, ¬ (eventAct e).IsWriteTo x) (hr : ∀ e ∈ es, ∀ v, eventAct e ≠ .read x v)
    (z : V) : Finishes scProgram (program c) (Function.update s x z) es (Function.update t x z) :=
  Proofs.finishes_update h hw hr z

/-- The same schedule works after updating the cell at every state. -/
theorem runsForever_update (h : RunsForever scProgram (program c) a path)
    (hw : ∀ i, ¬ (eventAct (a i)).IsWriteTo x) (hr : ∀ i v, eventAct (a i) ≠ .read x v)
    (z : V) : RunsForever scProgram (program c) a (fun i => Function.update (path i) x z) :=
  Proofs.runsForever_update h hw hr z

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Locality
