module

import Silmaril.Logic.WhileInstitution.Pomsets.ProgramOrder.Thms

/-! # Separating raw, isomorphism-closed and relabelled comparisons -/

namespace Silmaril.Proofs.Logic.WhileInstitution.Pomsets.Examples

open Silmaril.Semantics Silmaril.Logic.WhileInstitution.Pomsets
open Silmaril.Logic.Institution.Observational (Sentence)
open While.Syntax (PCmd)

private def event (x : UInt8) : Set (Pomset.{0} UInt8) := {Pomset.single x}

private def raw : PCmd UInt8 Empty → Set (Pomset.{0} UInt8) :=
  Pomset.While.Shared.parallel {Pomset.empty} event Empty.elim

private def fork (x y : UInt8) : PCmd UInt8 Empty := .par (.atom x) (.atom y)

/-- The raw sum carrier records which byte labels the left occurrence. -/
private theorem swapped_fork :
    Sentence.Holds (observe raw) (.eq (fork 7 9) (fork 9 7)) ∧
      ¬ Sentence.Holds raw (.le (fork 7 9) (fork 9 7)) := by
  refine ⟨par_comm {Pomset.empty} event Empty.elim (.atom 7) (.atom 9), ?_⟩
  intro h
  have hp : Pomset.par (Pomset.single 7) (Pomset.single 9) ∈ raw (fork 7 9) :=
    ⟨_, rfl, _, rfl, rfl⟩
  obtain ⟨_, rfl, _, rfl, he⟩ := h hp
  unfold Pomset.par Pomset.single at he
  injection he with hE hlt hl
  exact (by decide : (7 : UInt8) ≠ 9) (congrFun hl (.inl PUnit.unit))

/-- Erasing the byte distinction changes the verdict even after isomorphism closure. -/
private theorem collapsed_bytes :
    Sentence.Holds (observe (relabel (fun _ => ()) raw)) (.eq (.atom 7) (.atom 9)) ∧
      ¬ Sentence.Holds (observe raw) (.le (.atom 7) (.atom 9)) :=
  collision (fun _ : UInt8 => ()) (by decide : (7 : UInt8) ≠ 9) rfl

/-- The comparison also transports to unfenced byte programs, even when the
branches contain loops or address the same location. -/
private theorem ppo_fork_comm (p q : While.PProgram String UInt8 Empty) :
    Sentence.Holds (observe SparcTso.Cmd.ppo)
      (.eq (While.SparcTso.toCmd (.par p q)) (While.SparcTso.toCmd (.par q p))) :=
  (holds_parallel_ppo_iff (.eq (.par p q) (.par q p))).mpr (par_comm _ _ _ p q)

end Silmaril.Proofs.Logic.WhileInstitution.Pomsets.Examples
