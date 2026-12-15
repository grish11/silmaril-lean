module

import Silmaril.Logic.PwTInstitution.Deep.Thms

/-! # Moving a deep in-place assignment across a restricted vocabulary -/

namespace Silmaril.Proofs.Logic.PwTInstitution.Deep.Examples

open CategoryTheory Silmaril.Logic.PwTInstitution Silmaril.Semantics
open PwT.Frontend (Command Term)
open scoped PwT.Frontend

private def one : PwT.Reg := ⟨1, by decide⟩
private def two : PwT.Reg := ⟨2, by decide⟩
private def S : Signature := ⟨fun r => decide (r = one), fun _ => false⟩

private def move : S ⟶ concrete :=
  ⟨⟨fun _ => ⟨two, rfl⟩, fun a b _ =>
    Subtype.ext ((of_decide_eq_true a.property).trans (of_decide_eq_true b.property).symm)⟩,
    Names.inclusion S.locs⟩

-- Outside the source vocabulary, the fallback collides with the image of one.
private theorem collision : resolve move.reg one = resolve move.reg two := rfl

private def rhs (r : PwT.Reg) : Term := .ifEq (.var r) (.byte 0) (.byte 7) (.byte 3)

private def query : Deep.Sentence S := ⟨PwT.initThread, one :=ₚ rhs one, by decide, false⟩

private theorem moved :
    Deep.translate move query = Deep.ofCommand PwT.initThread (two :=ₚ rhs two) false := rfl

private def target : Model concrete :=
  ⟨inclusion concrete, {PwT.Frontend.assigned two (rhs two)}⟩

private theorem viaReduct : (Deep.commandInstitution.I.obj S).Sat (target.reduct move) query := by
  apply ((Deep.commandInstitution.I.map move).sat target query).mp
  change (Deep.commandInstitution.I.obj concrete).Sat target (Deep.translate move query)
  rw [moved, target, Deep.ofCommand_iff]
  exact ⟨_, rfl, PwT.Frontend.assigned_result _ _ _ rfl, Bool.false_ne_true.elim⟩

-- No memory location is in scope, even if it shares the destination's number.
private theorem memoryOutOfScope : ¬ Deep.Scoped S (.store ⟨one⟩ .relaxed (rhs one)) := by decide

end Silmaril.Proofs.Logic.PwTInstitution.Deep.Examples
