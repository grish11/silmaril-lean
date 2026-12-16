module

public import Silmaril.SSA.VectorTypicality.Rules.Thms
public import Silmaril.SSA.VectorTypicality.Graph.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

variable {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)} {d n k : ℕ}
  {r : RTm (model N) Γ (.arr A) .reg}

private theorem identity_body :
    Der (specs N) (effects N)
      (.reg .part (LTyR.arr A U .one).wk (RTm.exit (.var .z)) U Fx.one) := by
  refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
  rintro ⟨γ, a⟩ w hw
  change w ∈ U.sat (γ, (model N).val (.var .z) (γ, a))
  simpa only [Model.val, Model.var] using hw

private theorem ssubst_stoup (hr : Block A d n r) : r.ssubst .stoup = r := by
  induction hr <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

/-- Stoup eta followed by stoup beta, in the original calculus. -/
private theorem identity_prefix (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U) :
    Der (specs N) (effects N) (.eqReg (.arr A U .one) r (.slet (.lam (RTm.exit (.var .z))) r) P) := by
  have ht := (block_total hr hp.named ok).forgetReg
  have hs := ssubst_stoup hr
  have h := Der.stoupBetaReg (Der.sletReg .stoup ht) (hs.symm ▸ ht)
  rw [hs] at h
  have he := Der.arrEta (t := .stoup) (Der.lam (identity_body (U := U))) .stoup
  exact .symmReg (.transReg (.congSletReg he ht.reflReg) h)

/-- Normalize to a client-supplied post using only the original typing
and entailment obligations. -/
theorem Proofs.normalize_to {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r : RTm (model N) Γ (.arr A) .reg} {Q : Post N Γ A} {d n k : ℕ}
    (hr : Block A d n r) (hp : Exact P) (hq : Q.Functional) (hv : LocalPost n r P (Q.hidden k))
    (hu : (Q.hidden k).Entails U) (φ : Fx) :
    Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r (spec k P Q) P) := by
  have ok : LocalPost n r P U := fun γ w hw =>
    ⟨(hv γ w hw).1, fun B a u hx hd hj => hu _ ((hv γ w hw).2 B a u hx hd hj)⟩
  refine .effEq (L := .arr A U .one) ?_ rfl
  refine .transReg (embed (identity_prefix hr hp ok)) ?_
  have hi : Instance (.arr A U .one) (.slet (.lam (RTm.exit (.var .z))) r) (spec k P Q) (P.star .emp) := by
    refine .replace (δ := Fx.one) (block_total hr hp.named hv) trivial hp hq ?_
    refine .conseq identity_body ?_
    change ((Q.hidden k).star .emp).Entails U
    rwa [star_emp]
  rw [star_emp] at hi
  exact derive hi

/-- Exactly k binders, including irrelevant padding if needed. -/
theorem Proofs.normalize {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)}
    {r : RTm (model N) Γ (.arr A) .reg} {d n k : ℕ}
    (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U)
    (hb : Live k n r P) (φ : Fx) :
    ∃ Q : Post N Γ A, Q.Functional ∧
      Der (vectorSpecs N) (effects N) (.eqReg (.arr A U φ) r (spec k P Q) P) := by
  obtain ⟨Q, hq, hv, hu⟩ := graph hr hp ok hb
  refine ⟨Q, hq, Proofs.normalize_to hr hp hq hv ?_ φ⟩
  exact fun _ _ ⟨ys, _, h⟩ => (hu _ ys _ _ h).2.1

end SSA.VectorTypicality
