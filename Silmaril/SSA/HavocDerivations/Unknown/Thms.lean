module

public import Silmaril.SSA.HavocDerivations.Read.Thms
public import Silmaril.SSA.HavocDerivations.Response.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Unknown

/-! # Opening an existential witness for the value of an independent cell -/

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
  {r : CTm (thr 𝔸) (.base .val :: Γ) k .reg} {ε : Fx}

local notation "V" => Ty.base SBase.val

/-- Both §4.8 laws for an independent read of unknown contents. The
suffix may rely on the cell holding exactly the value just returned. -/
theorem read_any (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk (pt l.wk (.var .z)) F.wk) ε)) :
    D (.eqReg b L (p.region Q SEOp.read l r) (.op SEOp.read l (CTm.havoc Q.wk r))
      (input Q (ptAny l) F)) :=
  Proofs.read_any p hd h

end SSA.HavocDerivations
