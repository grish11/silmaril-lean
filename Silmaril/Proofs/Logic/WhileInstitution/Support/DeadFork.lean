module

import Mathlib.Data.Set.Insert
import Silmaril.Logic.Institution.Observational.Sentence
import Silmaril.Logic.WhileInstitution.Support.Thms
import Silmaril.Semantics.SparcTso.WhilePO.Shared.Thms
import Silmaril.Semantics.While.Quotation.Defs

/-! # Mutual program-order refinement can change syntactic support and warnings -/

namespace Silmaril.Proofs.Logic.WhileInstitution.Support.DeadFork

open Silmaril.Logic.Institution.Observational (Sentence)
open Silmaril.Logic.WhileInstitution.Support
open Silmaril.Semantics (Pomset)
open Silmaril.Semantics.While
open Silmaril.Semantics.While.SparcTso (toCmd)
open Silmaril.Semantics.SparcTso (Cmd BExp TPomset seqSet)
open Silmaril.Semantics.SparcTso.WhilePO.Shared (program program_eq_ppo)

def deadFork : PProgram String UInt8 Empty :=
  while%[if false then { x := x ∥ x := x } else { skip }]

def skips : PProgram String UInt8 Empty :=
  while%[if false then { skip } else { skip }]

/-- The literal guard and the selected arm each contribute a skip action. -/
def twoSkips : TPomset String UInt8 := Pomset.seq (Pomset.single .skip) (Pomset.single .skip)

private theorem false_ppo (c : Cmd String UInt8) :
    (Cmd.ite (.lit false) c .skip).ppo = {twoSkips} := by
  ext P
  simp [Cmd.ppo, seqSet, BExp.ppoAt, BExp.ppo, twoSkips]

theorem same_program_order :
    (toCmd deadFork).ppo = {twoSkips} ∧ (toCmd skips).ppo = {twoSkips} :=
  ⟨false_ppo _, false_ppo _⟩

theorem mutual_refinement :
    Sentence.Holds program (.le deadFork skips) ∧ Sentence.Holds program (.le skips deadFork) := by
  simp [Sentence.Holds, program_eq_ppo, same_program_order.1, same_program_order.2]

theorem different_support :
    let a := summarizePar Empty.elim deadFork
    let b := summarizePar Empty.elim skips
    a.accesses .read = ["x", "x"] ∧ a.accesses .write = ["x", "x"] ∧
      b.accesses .read = [] ∧ b.accesses .write = [] ∧
      "x" ∈ support a.accesses ∧ "x" ∉ support b.accesses ∧
      a.Warns "x" ∧ a.HasWarning ∧ ¬ b.HasWarning := by decide

end Silmaril.Proofs.Logic.WhileInstitution.Support.DeadFork
