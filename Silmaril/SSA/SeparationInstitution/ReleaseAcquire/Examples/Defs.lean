module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Languages
public import Silmaril.SSA.SeparationInstitution.Dynamic.Thms

/-! # An open lexical SSA program with two exits -/

@[expose] public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples

open _root_.SSA _root_.SSA.Ref
open scoped ProdAlg
noncomputable section

abbrev inputs : Ctx Std.sig := [.sum .unit .unit]

abbrev exits : Ctx Std.sig := [.unit, .unit]

/-- Branch to the first or the second exit according to the sum input. -/
def choose : Rgn Std.sig inputs exits :=
  .case (ε := .pure) (.var .z) (.br .z .unit) (.br (.s .z) .unit)

variable (A : Type) [DecidableEq A] [Infinite A]

/-- Both exits return with no outstanding obligations. -/
def returns (Γ : Ctx Std.sig) : LTyR (Std.thr A).parts Γ (lty exits) :=
  .prod (.prod .top (Dynamic.finish A ⊤)) (Dynamic.finish A ⊤)

end
end Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Examples
