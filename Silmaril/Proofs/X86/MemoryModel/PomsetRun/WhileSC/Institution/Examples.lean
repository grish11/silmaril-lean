module

import Silmaril.Logic.WhileInstitution.Brookes.Thms
import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution.Thms
import Silmaril.X86.MemoryModel.SparcTsoSC.ProgramOrder.Thms

/-! # A trailing skip separates two WHILE models on the same byte assignment -/

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution

open CategoryTheory
open Silmaril.Logic.WhileInstitution Silmaril.Logic.WhileInstitution.Signatures
open Silmaril.Logic.Institution.Observational (Sentence)
open Silmaril.Semantics.While (Atom BExpr Program)
open Silmaril.Semantics.Brookes (Behavior Command)
open SparcTsoSC

private abbrev A := atoms (𝟭 Type) UInt8 (fixed Type Empty)
private abbrev G := guards (𝟭 Type) UInt8
private abbrev Heap := String → UInt8
local instance : DecidableEq ((𝟭 Type).obj String) := inferInstanceAs (DecidableEq String)

private def write : Program String UInt8 Empty := .atom (.assign "x" (.val 7))
private def claim : Sentence (Program String UInt8 Empty) := .eq (.seq write .skip) write

/-- The literal contributes a fence before the store. An extra skip would
require a fence after it. The Brookes equation holds for every leaf interpretation. -/
private theorem write_skip (atom : Atom String UInt8 Empty → Command Heap)
    (guard : BExpr String UInt8 → Behavior Heap Bool) :
    (seqInst A G (Heap × Heap)).Sat (S := String) (Brookes.seqModel atom guard) claim ∧
      ¬(seqInst A G (Observation Unit String UInt8)).Sat (S := String) (seqModel Unit) claim := by
  refine ⟨Brookes.sat_seq_skip A G String atom guard write, ?_⟩
  intro h
  have hp := (sat_toPar Unit (𝟭 Type) String claim).mpr h
  have he := (holds_eq_iff Unit (.seq write.toPar .skip) write.toPar).mp hp (fun _ => 0)
  let es : List (Silmaril.Memory.Event Unit String UInt8) := [.fence (), .store () "x" 7]
  have hw : es ∈ scRuns (Semantics.While.SparcTso.toCmd write.toPar) (fun _ => 0) :=
    mem_scRuns_assign_val.mpr ⟨(), (), rfl⟩
  rw [← he] at hw
  obtain ⟨l, _, r, hr, eq⟩ := mem_scTraces_seq.mp hw.1
  obtain ⟨t, rfl⟩ := mem_scTraces_skip.mp hr
  have := congrArg List.reverse eq
  simp [es] at this

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Institution
