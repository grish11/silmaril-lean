module

import Silmaril.Semantics.While.Quotation.Defs
import Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Shared.Thms

/-! # A shared WHILE tree takes one round and exits on a fresh read -/

namespace Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Shared

open Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.Machine.PomsetRun.While
open Silmaril.Memory (Event)

open Silmaril.Semantics.While in
private def setOnce : While.Program String UInt8 Empty :=
  while%[while x = 0 do { x := 1 }]

private def trace : List (Event Unit String UInt8) :=
  [.load () "x" 0, .fence (), .fence (), .store () "x" 1, .load () "x" 1, .fence ()]

example (s : String → UInt8) (hs : s "x" = 0) :
    Finishes scProgram (WhilePO.Shared.program setOnce.toPar) s trace
      (Function.update s "x" 1) := by
  let b : BExp String UInt8 := .rel (fun l r => decide (l = r)) (.var "x") (.val 0)
  let c : Cmd String UInt8 := .assign "x" (.val 1)
  let G : UInt8 → TPomset String UInt8 := fun v => .par (.single (.read "x" v)) (.single .skip)
  let W : TPomset String UInt8 := .seq (.single .skip) (.single (.write "x" 1))
  have hg (v : UInt8) : G v ∈ b.ppoAt (decide (v = 0)) :=
    ⟨_, v, _, 0, ⟨v, rfl⟩, rfl, rfl⟩
  have hw : W ∈ c.ppo := ⟨_, 1, rfl, rfl⟩
  let P := (G 0).seq (W.seq (G 1))
  have hp : P ∈ (Cmd.whileDo b c).ppo :=
    .inl (Set.mem_iUnion.mpr ⟨1, G 0, hg 0, _, ⟨W, hw, G 1, hg 1, rfl⟩, rfl⟩)
  have gl (v) : (G v).IsLinearization [.read "x" v, .skip] :=
    Pomset.IsLinearization.par_of_split [.inl (Act.read "x" v), .inr Act.skip]
      (Pomset.isLinearization_single _) (Pomset.isLinearization_single _)
  have wl : W.IsLinearization [.skip, .write "x" 1] :=
    (Pomset.isLinearization_single _).seq_append (Pomset.isLinearization_single _)
  have hl : P.IsLinearization (trace.map SparcTsoSC.eventAct) :=
    (gl 0).seq_append (wl.seq_append (gl 1))
  refine Shared.finishes_iff.mpr ⟨⟨P, hp, scLinearization_iff.mpr hl⟩, ?_⟩
  exact Silmaril.Memory.SC.run_eq_some_iff.mp (by simp [trace, Silmaril.Memory.SC.run, hs])

end Silmaril.X86.MemoryModel.PomsetRun.WhileSC.Shared
