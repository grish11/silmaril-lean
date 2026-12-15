module

public import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution.Defs
import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Shared.Thms

public section

namespace Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Institution

open Silmaril.X86.MemoryModel.PomsetRun.WhileSC
open Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution (parModel)
open Silmaril.X86.MemoryModel.SparcTsoSC (scRuns)
open Silmaril.Semantics.While (PProgram)
open Silmaril.Semantics.While.SparcTso (toCmd)

universe u

theorem le_iff (T : Type u) {X V : Type u} [DecidableEq X] (p q : PProgram X V Empty) :
    parModel T p ⊆ parModel T q ↔
      ∀ s, scRuns (Tid := T) (toCmd p) s ⊆ scRuns (toCmd q) s := by
  constructor
  · intro h s es he
    obtain ⟨t, ht⟩ := Shared.finishes_iff_scRuns.mpr he
    exact Shared.finishes_iff_scRuns.mp ⟨t, h (a := (s, es, t)) ht⟩
  · rintro h ⟨s, es, t⟩ ht
    obtain ⟨hp, execution⟩ := Shared.finishes_iff.mp ht
    have hq := h s (a := es) ⟨hp, t, execution⟩
    exact Shared.finishes_iff.mpr ⟨hq.1, execution⟩

end Silmaril.Proofs.X86.MemoryModel.PomsetRun.WhileSC.Institution
