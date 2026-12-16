module

public import Silmaril.SSA.HavocDerivations.Response.Defs
import Silmaril.Proofs.SSA.HavocDerivations.Response

/-! # Reducing arbitrary suffixes and frames to a single return test -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q R : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
  {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {s r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg} {ε : Fx}

/-- All three regions are typable at the same split and weakened effect. -/
theorem typed (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε)) :
    D (.reg .part L (p.region Q f v r) (input Q ((spec f).preAt v e) F) Fx.none) :=
  Proofs.typed p hd h

/-- Replace a typed suffix equation at any of the three placements. -/
theorem placement_congr (p : Placement) (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.eqReg b L.wk r s (input Q.wk ((spec f).postAt v e) F.wk))) :
    D (.eqReg b L (p.region Q f v r) (p.region Q f v s) (input Q ((spec f).preAt v e) F)) :=
  Proofs.placement_congr p hd h

/-- An equation on the primitive response transports through a framed
stoup and a response-dependent, possibly threaded, suffix. -/
theorem of_response {p t : Placement}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : R.Entails ((spec f).preAt v e))
    (test : D (.eqReg b (resultType Q f v e)
      (p.region Q f v (response (sig.etrg f))) (t.region Q f v (response (sig.etrg f)))
      (liftA T (Q.star R))))
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε)) :
    D (.eqReg b L (p.region Q f v r) (t.region Q f v r) (input Q R F)) :=
  Proofs.of_response hd sub test h

/-- The test with no extra frame characterizes derivability for every
frame and every partially typed suffix. No condition on the kind of
primitive or choice of the two placements is needed. -/
theorem response_iff {p t : Placement}
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (sub : R.Entails ((spec f).preAt v e)) :
    D (.eqReg b (resultType Q f v e)
      (p.region Q f v (response (sig.etrg f))) (t.region Q f v (response (sig.etrg f)))
      (liftA T (Q.star R))) ↔
    ∀ (F : CAssn T Γ) (k : sig.LTy) (L : LTyR (thr 𝔸).parts Γ k)
      (r : CTm T (sig.etrg f :: Γ) k .reg) (ε : Fx),
      D (.reg .part L.wk r (input Q.wk ((spec f).postAt v e) F.wk) ε) →
      D (.eqReg b L (p.region Q f v r) (t.region Q f v r) (input Q R F)) :=
  Proofs.response_iff hd sub

/-- At one suffix, exchange implies absorption by congruence and
idempotence. No exchange hypothesis at a doubled suffix is needed. -/
theorem past_of_exchange
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L (.op f v r) ((liftA T Q).star F) ε))
    (eq : D (.eqReg b L (CTm.havoc Q (.op f v r)) (.op f v (CTm.havoc Q.wk r))
      ((liftA T Q).star F))) :
    D (.eqReg b L (CTm.havoc Q (.op f v (CTm.havoc Q.wk r)))
      (.op f v (CTm.havoc Q.wk r)) ((liftA T Q).star F)) :=
  Proofs.past_of_exchange hd h eq

end SSA.HavocDerivations
