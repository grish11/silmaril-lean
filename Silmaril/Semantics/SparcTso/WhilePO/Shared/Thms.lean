module

public import Silmaril.Semantics.SparcTso.WhilePO.Shared.Defs
public import Silmaril.Semantics.Pomset.While.Shared.Thms
public import Silmaril.Semantics.SparcTso.WhilePO.Thms
public import Silmaril.Semantics.While.SparcTso.Syntax.Thms

/-! # Interpreting before or after translating shared WHILE -/

public section

namespace Silmaril.Semantics.SparcTso.WhilePO.Shared

open Silmaril.Semantics.While (PProgram Program)
open Silmaril.Semantics.While.SparcTso (toAtom toBExp toCmd fromCmd seqToCmd)

universe u v w x

variable {X : Type u} {V : Type v} {L : Type w}

/-- Works for any assignment and guard languages on the SPARC tree. -/
theorem parallel_eq_denote (skip : Pomset.While.Language.{x} L)
    (assign : X → VExp X V → Pomset.While.Language.{x} L)
    (guard : BExp X V → Bool → Pomset.While.Language.{x} L) (p : PProgram X V Empty) :
    Pomset.While.Shared.parallel skip (denote skip assign guard ∘ toAtom) (guard ∘ toBExp) p =
      denote skip assign guard (toCmd p) := by
  unfold Pomset.While.Shared.parallel
  induction p <;>
    simp only [Silmaril.Semantics.While.Syntax.PCmd.fold, toCmd, denote, Function.comp_apply, *]

theorem program_eq (p : PProgram X V Empty) : program p = WhilePO.program (toCmd p) :=
  parallel_eq_denote Cmd.skip.ppo (fun x e => (Cmd.assign x e).ppo) BExp.ppoAt p

theorem program_eq_ppo (p : PProgram X V Empty) : program p = (toCmd p).ppo :=
  (program_eq p).trans (WhilePO.program_eq_ppo _)

theorem program_fromCmd (c : Cmd X V) : program (fromCmd c) = c.ppo := by
  rw [program_eq_ppo, Silmaril.Semantics.While.SparcTso.to_fromCmd]

theorem sequential_eq_ppo (p : Program X V Empty) :
    Pomset.While.Shared.sequential Cmd.skip.ppo (WhilePO.program ∘ toAtom) (BExp.ppoAt ∘ toBExp) p =
      (seqToCmd p).ppo := by
  rw [← Pomset.While.Shared.parallel_toPar]
  exact program_eq_ppo p.toPar

end Silmaril.Semantics.SparcTso.WhilePO.Shared
