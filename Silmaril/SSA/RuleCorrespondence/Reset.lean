module

public import Silmaril.SSA.ResourceLaws.Derivation.Thms
public import Silmaril.SSA.RuleCorrespondence.Control
import Silmaril.Proofs.SSA.RuleCorrespondence.Reset

/-!
# Equality up to a reset in the base proof system

New proofs for Neel Krishnaswami's *ssa-v2*, base §4.9 and theory §1.9.
See `NOTICES/KrishnaswamiSSA`. The label results complement the region
rule `Ref.RepresentationHavoc.useAfter` and the idempotence results in
`ResourceLaws`.
-/

public section

namespace SSA.RuleCorrespondence

open Ref BaseStructure Nom Silmaril.SSA.FixIgnores

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {k l j : S.LTy}
  {K : LTyR I Γ k} {L : LTyR I Γ l} {M : LTyR I Γ j}

/-- Use a label equation modulo a reset that is absorbed by the actual
continuation. No typing of the fully inlined body is needed. -/
theorem derive_label_use {t u : RTm I Γ k (.lab j)} {z : RTm I Γ k (.lab k)} {c : RTm I Γ l (.lab k)}
    (hz : Der Sg E (.lab .part K z K)) (hc : Der Sg E (.lab .part L c K))
    (hzc : Der Sg E (.lab .part L (z.ssubst c) K)) (ignores : Der Sg E (.eqLab L c (z.ssubst c) K))
    (ht : Der Sg E (.lab .part K t M)) (hu : Der Sg E (.lab .part K u M))
    (ht' : Der Sg E (.lab .part K (t.ssubst z) M)) (hu' : Der Sg E (.lab .part K (u.ssubst z) M))
    (eq : Der Sg E (.eqLab K (t.ssubst z) (u.ssubst z) M)) :
    Der Sg E (.eqLab L (.slet c t) (.slet c u) M) :=
  Proofs.derive_label_use hz hc hzc ignores ht hu ht' hu' eq

variable {A : S.Ty} {P Q Q' : Assn I (A :: Γ)} {t : RTm I Γ l (.lab (.arr A))}

/-- Ignoring a precise part implies ignoring any stronger assertion
about that part. Only typings cross the argument binder. -/
theorem ignores_weaken (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)
    (entail : Q'.Entails Q) (ht : Der Sg E (.lab .part L t (inv P Q)))
    (htA : Der Sg E (.lab .part (L.wk (A := A)) t.wk (inv P Q).wk))
    (hreset : Der Sg E (.lab .part (L.wk (A := A)) (hv Q t).wk (inv P Q).wk))
    (eq : Der Sg E (.eqLab L t (hv Q t) (inv P Q))) :
    Der Sg E (.eqLab L t (hv Q' t) (inv P Q')) :=
  Proofs.ignores_weaken g hq entail ht htA hreset eq

/-- Resetting at a jump absorbs a preceding havoc of the same part.
The entry may depend on the argument. The removed part is fixed before
the jump. The stoup itself needs no weakening lemma. -/
theorem jump_ignores {B : Assn I Γ} (g : EffectSubst E) (q : Silmaril.SSA.FixIgnores.Precise B)
    (v : Tm S .pure Γ A) :
    let r := RTm.app (entry B.wk) v
    Der Sg E (.eqReg (inv P B.wk) r (RTm.havoc B r) ((P.subst v).star B)) :=
  Proofs.jump_ignores g q v

end SSA.RuleCorrespondence
