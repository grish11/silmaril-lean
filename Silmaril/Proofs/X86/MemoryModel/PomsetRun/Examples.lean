module

import Silmaril.X86.MemoryModel.PomsetRun.Thms
import Silmaril.X86.MemoryModel.SparcTsoFifo.Thms
import Silmaril.X86.MemoryModel.Tso.Thms
import Silmaril.X86.MemoryModel.SparcTsoSC.Thms

/-! # Word-granular memory counterexamples -/

namespace Silmaril.X86.MemoryModel.PomsetRun

open Silmaril.Machine.PomsetRun Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.Memory (Event)
open Silmaril.Memory.TSO.Litmus (initial afterLeft)

-- One SC schedule succeeds; a different linearization of the same
-- program order fails. Acceptance is existential in the schedule.
open SparcTsoSC.Example22 in
example (m : Unit → ℕ) :
    (∃ m', Accepts scProgram Example22.pomset m threadTrace m') ∧
    Example22.pomset.IsLinearization (linTrace.map SparcTsoSC.eventAct) ∧
    ¬ ∃ m', Accepts scProgram Example22.pomset m linTrace m' := by
  exact ⟨(scProgram_consistent_iff thread).mpr (thread_tso m), lin.isLinearization,
    fun h => lin_not_tso m ((scProgram_consistent_iff lin).mp h)⟩

-- A single ordering of the store-buffering litmus separates the two machines.
example : ∃ es : List (Event Bool Bool ℕ),
    (∃ t, Accepts weakTso (.ofList es) initial es t) ∧
    ¬ Silmaril.Machine.PomsetRun.Executable sc (.ofList es) Silmaril.Memory.SC.Litmus.initial := by
  obtain ⟨es, shuffle, t, run⟩ := Tso.store_buffering_allowed
  refine ⟨es, ⟨t, weakTso_iff.mpr ⟨Pomset.isLinearization_ofList _, run⟩⟩, ?_⟩
  rintro ⟨word, m, h⟩
  obtain ⟨lin, path⟩ := sc_iff.mp h
  exact Tso.sc_store_buffering_forbidden ⟨word, lin.eq_of_ofList.symm ▸ shuffle, m, path⟩

-- The fence is visible in weak TSO and has no tagged representative.
example : Accepts weakTso (.ofList [.fence false]) initial [.fence false] initial ∧
    ¬ ∃ R : Pomset.{0} (Bool × Act Bool ℕ), Accepts fifo R initial [.fence false] initial := by
  refine ⟨weakTso_iff.mpr ⟨Pomset.isLinearization_ofList _, ?_⟩, ?_⟩
  · exact .cons (Silmaril.Memory.TSO.Step.fence initial false rfl).weak (.nil _)
  · rintro ⟨_, h⟩
    exact fifo_no_fence h false (by simp)

-- A flush-only schedule changes memory with no visible event. An empty
-- weak execution cannot have these endpoints.
example : ∃ s, Accepts fifo (.ofList [(false, .write false 1)]) afterLeft [] s ∧
    ¬ Accepts weakTso (.ofList []) afterLeft [] s := by
  let s : Tso.State Bool Bool ℕ :=
    ⟨Function.update afterLeft.memory false 1, Function.update afterLeft.buffer false []⟩
  have flush : SparcTsoFifo.TStep afterLeft (false, .write false 1) s :=
    SparcTsoFifo.tstep_write_iff.mpr ⟨[], rfl, rfl⟩
  refine ⟨s, ⟨_, fifo_runs_iff.mpr ⟨Pomset.isLinearization_ofList _, .cons flush (.nil _)⟩, rfl⟩, ?_⟩
  intro h
  have eq : afterLeft = s := by
    have path := (weakTso_iff.mp h).2
    exact Cslib.LTS.MTr.nil_eq weakTso.lts (mtr_iff_execution.mpr path)
  have impossible : (0 : ℕ) = 1 := congrArg (fun z => z.memory false) eq
  exact Nat.zero_ne_one impossible

end Silmaril.X86.MemoryModel.PomsetRun
