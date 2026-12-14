module

import Silmaril.Logic.WhileInstitution.SparcTso.Thms
import Silmaril.Semantics.Pomset.Thms
import Silmaril.Semantics.SparcTso.Fence.Thms
import Silmaril.Semantics.SparcTso.Laws.Thms
import Silmaril.Semantics.SparcTso.Observation.Thms

/-! # Buffered comparison, skips and infinite executions -/

namespace Silmaril.Proofs.Logic.WhileInstitution.SparcTso.Examples

open CategoryTheory Silmaril.Logic.WhileInstitution
open Silmaril.Logic.WhileInstitution.SparcTso
open Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.Semantics.While.SparcTso
open Silmaril.Logic.Institution.Observational (Sentence)

private abbrev I := 𝟭 (Type)
private abbrev O := Observation Bool UInt8

-- Both the equation and its interpretation live in the parallel institution.
example (p q : While.PProgram Bool UInt8 Empty) :
    ((inst (parallel I UInt8) O).I.obj Bool).Sat
      ((parComorphism I UInt8 O).mod Bool (bound id)) (.eq (.par p q) (.par q p)) :=
  (par_buffered_eq_iff (Loc := Bool) I Bool id _ _).2 (CmdEquiv.par_comm _ _)

-- Start with a SPARC comparison and recover its buffered meaning in WHILE.
example (c d : Cmd Bool UInt8) :
    ((inst (parallel I UInt8) O).I.obj Bool).Sat
      ((parComorphism I UInt8 O).mod Bool (buffered (Loc := Bool)))
      ((fromSparcComorphism UInt8 O).sen Bool (.eq c d)) ↔ CmdEquiv c d :=
  (fromSparc_satisfaction UInt8 O Bool buffered (.eq c d)).trans (buffered_eq_iff c d)

-- Erasing a skip changes the buffered model even on sequential trees.
example :
    ¬ ((inst (sequential I UInt8) O).I.obj Bool).Sat
      ((seqComorphism I UInt8 O).mod Bool (bound id)) (.eq (.seq .skip .skip) .skip) :=
  fun h => not_cmdEquiv_skip_skip ((seq_buffered_eq_iff (Loc := Bool) I Bool id _ _).1 h)

example : CmdEquivSkip (.seq .skip .skip : Cmd Bool UInt8) .skip :=
  CmdEquivSkip.skip_seq _

private def store : While.PProgram Bool UInt8 Empty := .atom (.assign true (.val 7))

-- A fork requires the buffer to be drained. Dropping one skip branch is unsound.
example : ¬ Sentence.Holds (buffered ∘ toCmd) (.eq (.par .skip store) store) :=
  fun h => not_cmdEquiv_skip_par true (7 : UInt8) ((buffered_eq_iff _ _).1 h)

-- Sequencing can leave a pending byte that no top-level fork can match.
example : ¬ Sentence.Holds (buffered ∘ toCmd) (.le (.seq store .skip) (.par store .skip)) := by
  intro h
  obtain ⟨P, hp⟩ := FCmd.assign_skip_buffered true (7 : UInt8)
  change (P, [(true, 7)]) ∈ (FCmd.ofCmd (toCmd (.seq store .skip))).pt [] at hp
  rw [FCmd.ofCmd_pt] at hp
  have obs : ([], P, [(true, 7)]) ∈ buffered (toCmd (.seq store .skip)) :=
    ⟨P, hp, ⟨Pomset.Iso.refl P⟩⟩
  obtain ⟨Q, hQ, _⟩ := h obs
  cases Cmd.pt_par_buf hQ

private def spin : While.Program Bool UInt8 Empty := .whileDo (.lit true) .skip

-- Buffered observations of a fork can contain infinitely many occurrences.
example : ∃ P : TPomset Bool UInt8,
    ([], P, []) ∈ buffered (toCmd (.par .skip spin.toPar)) ∧ ¬ Finite P.E := by
  obtain ⟨P, hP, hinf⟩ := Cmd.par_while_infinite (.skip : Cmd Bool UInt8) (.lit true) .skip
    ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
  exact ⟨P, ⟨P, hP, ⟨Pomset.Iso.refl P⟩⟩, hinf⟩

-- The unforked loop has no finite endpoints but does admit an infinite phase chain.
example (σ : BState Bool UInt8) (hf : σ.Finite) :
    (seqToCmd spin).exec = ∅ ∧
      ∃ E ∈ Phased.chainsFrom (seqToCmd spin).ptso σ, Infinite E.E :=
  ⟨Cmd.while_true_exec _, Cmd.while_true_skip_infinite σ hf⟩

end Silmaril.Proofs.Logic.WhileInstitution.SparcTso.Examples
