module

public import Silmaril.SSA.HavocDerivations.Response.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Allocation

/-! # Exchange allocation with inhale, then with a single-cell reset -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {l : Tm sig .pure Γ (.base .loc)}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) k .reg} {ε : Fx}

local notation "Loc" => Ty.base SBase.loc

/-- A unit inhale commutes with allocation. The inhaled assertion
need not be precise or available. The allocated name remains bound. -/
theorem inhale_alloc
    (h : D (.reg .part L.wk r (input Q.wk (pt (.var .z) w.wk) F.wk) ε)) :
    D (.eqReg b L (.inhale .unit Q.wk (CTm.op SEOp.alloc w r).wk)
      (.op SEOp.alloc w (.inhale .unit Q.wk.wk r.wk)) F) :=
  Proofs.inhale_alloc h

end SSA.HavocDerivations
