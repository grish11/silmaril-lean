module

public import Silmaril.SSA.StoupRead.Path.Thms
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! # Stoup substitution with Neel Krishnaswami's standard signature equations -/

public section

namespace Silmaril.SSA.StoupRead.Standard

open _root_.SSA Ref RefinedConcurrent
open scoped Pointwise ProdAlg

/-- Adding the standard heap equations does not remove the obstruction. -/
theorem failures (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    RegionFailure (Std.ax 𝔸) ∧ LabelFailure (Std.ax 𝔸) :=
  ⟨standard_fails_with (Std.ax 𝔸), label_standard_fails_with Std.ax_substClosed⟩

/-- Without the imprecise observation the two reads compose under the same equations. -/
theorem twice (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx Std.sig}
    (v : Tm Std.sig .pure Γ (.base .loc)) :
    let r := readJump (𝔸 := 𝔸) v
    let t := CTm.lam (A := .unit) (readJump (𝔸 := 𝔸) v.wk)
    let Q := owned (𝔸 := 𝔸) v
    CDer (Std.specs 𝔸) (Std.eff 𝔸) (Std.ax 𝔸)
      (.reg .tot (.arr .unit Q.wk Fx.one) (r.ssubst t) Q Fx.one) :=
  read_twice (CLaw.substClosed Std.ax_substClosed) v

end Silmaril.SSA.StoupRead.Standard
