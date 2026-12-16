module

public import Silmaril.SSA.HavocDerivations.Defs

/-! # The three placements in Neel Krishnaswami's concurrent equations §4.8 -/

@[expose] public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)

/-- Position of the reset relative to the primitive call. -/
inductive Placement where
  | before
  | after
  | both

/-- Form the region, weakening the footprint under the response binder. -/
noncomputable def Placement.region {k : sig.LTy} (p : Placement) (Q : Assn (model 𝔸) Γ)
    (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (r : CTm T (sig.etrg f :: Γ) k .reg) :
    CTm T Γ k .reg :=
  match p with
  | .before => CTm.havoc Q (.op f v r)
  | .after => .op f v (CTm.havoc Q.wk r)
  | .both => CTm.havoc Q (.op f v (CTm.havoc Q.wk r))

/-- The test sends the response directly to its only exit. -/
noncomputable def response (A : sig.Ty) : CTm T (A :: Γ) (.arr A) .reg :=
  .app .stoup (.var .z)

/-- Require exactly the ghost footprint and the postcondition at the
response. No extra frame and no effect annotation are needed. -/
noncomputable def resultType (Q : Assn (model 𝔸) Γ) (f : SEOp)
    (v : Tm sig .pure Γ (sig.esrc f)) (e : Tm sig .pure Γ (spec f).G) :
    LTyR (thr 𝔸).parts Γ (.arr (sig.etrg f)) :=
  .arr _ (liftA T (Q.wk.star ((spec f).postAt v e))) Fx.none

end SSA.HavocDerivations
