module

public import Silmaril.Logic.PwTInstitution.Thms
public import Silmaril.Logic.PwTInstitution.Draft.Defs

/-! # The draft fragment as a separate institution -/

@[expose] public section

namespace Silmaril.Logic.PwTInstitution

open Silmaril.Semantics Silmaril.Logic.Institution

def draftInstitution (a : PwT.DraftRead) (k : PreScope) : Inst :=
  ⟨Signature, institution (draftFragment a k)⟩

theorem draft_ofStmt_iff (a : PwT.DraftRead) (k : PreScope) (α : PwT.ThreadId)
    (s : PwT.Stmt) (P : PwT.Model) :
    ((draftInstitution a k).I.obj concrete).Sat ⟨inclusion concrete, {P}⟩ (ofStmt α s false) ↔
      draftDenotes a k α s P := by
  change Satisfies (draftFragment a k) _ _ ↔ _
  rw [singleton_iff]
  simp [draftFragment, ofStmt]

end Silmaril.Logic.PwTInstitution
