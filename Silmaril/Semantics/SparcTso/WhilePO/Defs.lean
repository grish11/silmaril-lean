module

public import Silmaril.Semantics.Pomset.While.Defs
public import Silmaril.Semantics.SparcTso.ProgramOrder.Defs

/-! # Interpreting the SPARC command tree over labelled pomset languages -/

@[expose] public section

namespace Silmaril.Semantics.SparcTso.WhilePO

open Pomset.While

universe u v w x

variable {X : Type v} {V : Type w} {L : Type x}

/-- Supply the leaf meanings and both outcome-indexed guard languages. -/
def denote (skip : Language.{u} L) (assign : X → VExp X V → Language.{u} L)
    (guard : BExp X V → Bool → Language.{u} L) : Cmd X V → Language.{u} L
  | .skip => skip
  | .assign x e => assign x e
  | .seq c d => seq (denote skip assign guard c) (denote skip assign guard d)
  | .par c d => par (denote skip assign guard c) (denote skip assign guard d)
  | .ite b c d => branch (guard b) (denote skip assign guard c) (denote skip assign guard d)
  | .whileDo b c => loop (guard b) (denote skip assign guard c)

/-- Reuse the paper's expression, assignment and skip clauses without
atomicizing the reads of an expression. -/
def program (c : Cmd X V) : Language.{0} (Act X V) :=
  denote Cmd.skip.ppo (fun x e => (Cmd.assign x e).ppo) BExp.ppoAt c

end Silmaril.Semantics.SparcTso.WhilePO
