module

public import Silmaril.SSA.HavocDerivations.Response.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Write

/-! # Exchange and absorption for an independent write of the current value -/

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
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.unit :: Γ) k .reg} {ε : Fx}

/-- A write to a cell already holding the given value satisfies both
§4.8 equations for arbitrary precise Q. The suffix need not ignore the
response variable. Take p to be before or both. -/
theorem write_same (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.write).postAt (.pair l w) .unit) F.wk) ε)) :
    D (.eqReg b L (p.region Q SEOp.write (.pair l w) r)
      (.op SEOp.write (.pair l w) (CTm.havoc Q.wk r)) (input Q (pt l w) F)) :=
  Proofs.write_same p hd h

end SSA.HavocDerivations
