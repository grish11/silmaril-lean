module

public import Silmaril.Logic.WhileInstitution.Pomsets.Fold.Thms
public import Silmaril.Semantics.SparcTso.WhilePO.Shared.Thms

/-! # Comparisons in the unbuffered Kavanagh–Brookes program-order model -/

public section

namespace Silmaril.Logic.WhileInstitution.Pomsets

open Semantics.SparcTso
open Semantics.While (Program PProgram)
open Semantics.While.SparcTso (toAtom toBExp toCmd seqToCmd)
open Institution.Observational (Sentence)

variable {X V : Type*}

/-- Translation to the unfenced syntax preserves and reflects comparisons of
program orders up to isomorphism, including for nested forks and loops. -/
theorem holds_parallel_ppo_iff (φ : Sentence (PProgram X V Empty)) :
    Sentence.Holds (observe Cmd.ppo) (φ.map toCmd) ↔
      Sentence.Holds (parModel Cmd.skip.ppo (WhilePO.program ∘ toAtom) (BExp.ppoAt ∘ toBExp)) φ :=
  holds_map_of_agreement toCmd _ _ (fun p =>
    congrArg (fun D => (Pomset.generate D).val) (WhilePO.Shared.program_eq_ppo p).symm) φ

/-- The sequential translation gives the same comparison with the sequential model. -/
theorem holds_sequential_ppo_iff (φ : Sentence (Program X V Empty)) :
    Sentence.Holds (observe Cmd.ppo) (φ.map seqToCmd) ↔
      Sentence.Holds (seqModel Cmd.skip.ppo (WhilePO.program ∘ toAtom) (BExp.ppoAt ∘ toBExp)) φ :=
  holds_map_of_agreement seqToCmd _ _ (fun p =>
    congrArg (fun D => (Pomset.generate D).val) (WhilePO.Shared.sequential_eq_ppo p).symm) φ

end Silmaril.Logic.WhileInstitution.Pomsets
