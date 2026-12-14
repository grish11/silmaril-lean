module

import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Thms

/-! # A peer write between two reads of one guard -/

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Machine.PomsetRun.While
open Silmaril.Memory (Event)

private def test : BExp Unit UInt8 := .rel (· == ·) (.var ()) (.var ())
private def reader : Cmd Unit UInt8 := .whileDo test .skip
private def writer : Cmd Unit UInt8 := .assign () (.val 1)
private def initial : Unit → UInt8 := fun _ => 0
private def trace : List (Event Bool Unit UInt8) :=
  [.load false () 0, .fence true, .store true () 1, .load false () 1]

-- The two reads choose different values. The writer's literal contributes
-- a skip label, matched by a fence. The loop exits on the first test.
example : Finishes scProgram (WhilePO.program (.par reader writer)) initial trace
    (Function.update initial () 1) := by
  let a : Act Unit UInt8 := .read () 0
  let b : Act Unit UInt8 := .read () 1
  let w : Act Unit UInt8 := .write () 1
  let R : TPomset Unit UInt8 := .par (.single a) (.single b)
  let W : TPomset Unit UInt8 := .seq (.single .skip) (.single w)
  have hr : R ∈ reader.ppo := by
    left
    apply Set.mem_iUnion.mpr
    exact ⟨0, .single a, 0, .single b, 1, ⟨0, rfl⟩, ⟨1, rfl⟩, rfl⟩
  have hw : W ∈ writer.ppo := ⟨_, 1, rfl, rfl⟩
  have rl : R.IsLinearization [a, b] :=
    Pomset.IsLinearization.par_of_split [.inl a, .inr b]
      (Pomset.isLinearization_single a) (Pomset.isLinearization_single b)
  have wl : W.IsLinearization [.skip, w] :=
    (Pomset.isLinearization_single _).seq_append (Pomset.isLinearization_single w)
  have lin : (R.par W).IsLinearization (trace.map SparcTsoSC.eventAct) :=
    Pomset.IsLinearization.par_of_split [.inl a, .inr .skip, .inr w, .inl b] rl wl
  refine finishes_iff.mpr ⟨⟨_, ⟨R, hr, W, hw, rfl⟩, scLinearization_iff.mpr lin⟩, ?_⟩
  exact Silmaril.Memory.SC.run_eq_some_iff.mp (by simp [trace, Silmaril.Memory.SC.run, initial])

-- The isolated projection of the reader is impossible, even though its
-- labels are a valid program order. This is why parallel checks one shared path.
example : ¬ ∃ t, Finishes scProgram (WhilePO.program reader) initial
    [.load false () 0, .load false () 1] t := by
  rintro ⟨t, h⟩
  have bad := Silmaril.Memory.SC.run_eq_some_iff.mpr (finishes_iff.mp h).2
  simp [Silmaril.Memory.SC.run, initial] at bad

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC
