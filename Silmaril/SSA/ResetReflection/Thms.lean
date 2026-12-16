module

public import Silmaril.SSA.FixIgnores.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Sound.Thms
import Silmaril.Proofs.SSA.ResetReflection.Entry
import Silmaril.Proofs.SSA.ResetReflection.Round

/-! The domain and inverse frame property of Neel Krishnaswami's precise reset. -/

public section

namespace SSA.ResetReflection

open Nom SepAlg Ref Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {P Q : Assn I (A :: Γ)}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W) (hq : Precise Q)
  {γ : I.env Γ} {x z : I.ty A} {w v g : W} {B : Finset 𝔸}

include h1 hq in
/-- At either endpoint of a concrete reset, exactly the same frames support P ∗ Q. -/
theorem frame_iff (ex : I.M.Exits ((entry Q).den γ x) w B z v) :
    I.M.SimGood ((inv P Q).post γ) g x w ↔ I.M.SimGood ((inv P Q).post γ) g z v :=
  Proofs.frame_iff h1 hq ex

include he hi h1 h2 hq

/-- The exact nonfaulting domain, even without a precondition on the remainder. -/
theorem safe_iff : ¬ I.M.Faults ((entry Q).den γ x) w ↔ w ∈ (inv .top Q).at γ x :=
  Proofs.safe_iff he hi h1 h2 hq

/-- A safe reset has an exit avoiding any finite set of forbidden names. -/
theorem exit_of_safe (nf : ¬ I.M.Faults ((entry Q).den γ x) w) (D : Finset 𝔸) :
    ∃ B v, Disjoint B D ∧ I.M.Exits ((entry Q).den γ x) w B x v :=
  Proofs.exit_of_safe he hi h1 h2 hq nf D

variable {l k : S.LTy} {K : LTyR I Γ k} {L : LTyR I Γ l}
  {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

/-- Erase a back-edge reset from a framed partial contract on an arbitrary prefix tree. -/
theorem reflect_triple {c : I.T (I.lab k ⊕ I.ty A)} {U : Set W}
    (hc : I.M.Triple (c.bind (Machine.hat ((entry Q).den γ))) U ((LTyR.prod K (inv P Q)).post γ)) :
    I.M.Triple c U ((LTyR.prod K (inv P Q)).post γ) :=
  Proofs.reflect_triple he hi h1 h2 hq hc

/-- Partial typings of the raw and modified rounds are equivalent in the original nominal model. -/
theorem round_iff :
    TypLab (.prod K (inv P Q)) (onBack Q t) (inv P Q) ↔ TypLab (.prod K (inv P Q)) t (inv P Q) :=
  Proofs.round_iff he hi h1 h2 hq

variable (premise : EqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))
include premise

/-- The printed premise suffices for outcome agreement even for an untyped exit handler. -/
theorem agreement : AgreeLab (.fix s t) (hv Q (.fix s t)) (inv P Q) :=
  Proofs.agreement he hi h1 h2 hq premise

/-- Given the printed premise, the only remaining semantic obligation is one loop typing. -/
theorem defined_iff : EqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q) ↔
    TypLab L (.fix s t) (inv P Q) :=
  Proofs.defined_iff he hi h1 h2 hq premise

/-- Either endpoint supplies the required typing. Effects are forgotten. -/
theorem endpoint_iff : TypLab L (.fix s t) (inv P Q) ↔
    TypLab L (hv Q (.fix s t)) (inv P Q) :=
  Proofs.endpoint_iff he hi h1 h2 hq premise

omit premise

/-- No admissible nominal interpretation of the original premises can separate
the endpoints. Only one §4.1 partial typing is needed for semantic validity. -/
theorem of_der {sg : Specs I} {E : EffAlg I}
    (actions : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (laws : ∀ {Δ : Ctx S} {j : S.LTy} (U : LTyR I Δ j) (r r' : RTm I Δ j .reg) (R : Assn I Δ),
      sg.ax U r r' R → EqReg U r r' R)
    (round : Der sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q)))
    (loop : Der sg E (.lab .part L (.fix s t) (inv P Q))) :
    EqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q) :=
  (defined_iff he hi h1 h2 hq (round.sound he hi h1 h2 actions laws)).mpr
    (ValidLab.typ (loop.sound he hi h1 h2 actions laws))

end SSA.ResetReflection
