module

public import Silmaril.Semantics.While.SparcTso.Syntax.Thms

/-! # An observation supported only at one fork -/

public section

namespace Silmaril.Proofs.Logic.WhileInstitution.SparcTso

open Silmaril.Semantics.While.SparcTso
open Silmaril.Semantics.SparcTso (Cmd)

theorem seq_restriction_not_injective (ι V O : Type*) [Nonempty O] :
    ¬ Function.Injective (fun M : Cmd ι V → Set O => M ∘ seqToCmd) := by
  let fork : Cmd ι V := .par .skip .skip
  have missing (p : Silmaril.Semantics.While.Program ι V Empty) : seqToCmd p ≠ fork := by
    intro h
    have e := congrArg fromCmd h
    rw [seqToCmd, from_toCmd] at e
    cases p <;> cases e
  let M : Cmd ι V → Set O := fun c => {_o | c = fork}
  let N : Cmd ι V → Set O := fun _ => ∅
  have same : M ∘ seqToCmd = N ∘ seqToCmd := by
    funext p
    exact Set.ext fun _ => iff_false_intro (missing p)
  intro inj
  obtain ⟨o⟩ := ‹Nonempty O›
  have h : o ∈ M fork := rfl
  rw [inj same] at h
  exact h

end Silmaril.Proofs.Logic.WhileInstitution.SparcTso
