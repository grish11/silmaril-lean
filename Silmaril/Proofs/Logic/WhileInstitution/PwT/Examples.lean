module

import Silmaril.Logic.WhileInstitution.PwT.Thms

namespace Silmaril.Proofs.Logic.WhileInstitution.PwT.Examples

open Silmaril.Logic.WhileInstitution.PwT
open Silmaril.Logic.PwTInstitution (Signature concrete)
open Silmaril.Semantics.PwT (Reg initThread)
open Silmaril.Semantics.PwT.Frontend (Term)

private def r : Reg := ⟨1, by decide⟩
private def g : Term := .ifEq (.var r) (.byte 0) (.byte 1) (.byte 255)

-- A fork nested inside a conditional remains a fork in the same position.
example : encode (.ite g (.par (.load r ⟨r⟩ .relaxed) (.fence .relaxed)) .skip) =
    .ite g (.par (.atom (.load r ⟨r⟩ .relaxed)) (.atom (.fence .relaxed))) .skip := rfl

-- Check both arms even when the guard is constant.
example : check concrete initThread
    (.ite (.byte 1) .skip (.par .skip (.whileDo (.byte 0) .skip))) true = none := rfl

private def regsOnly : Signature := ⟨fun _ => true, fun _ => false⟩

example : (check regsOnly initThread (.atom (.assign r g)) false).isSome := by decide
example : check regsOnly initThread (.atom (.store ⟨r⟩ .relaxed g)) false = none := rfl

end Silmaril.Proofs.Logic.WhileInstitution.PwT.Examples
