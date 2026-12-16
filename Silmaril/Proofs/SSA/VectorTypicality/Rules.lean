module

public import Silmaril.SSA.VectorTypicality.Continuation.Thms
public import Silmaril.SSA.VectorTypicality.Embedding.Thms

/- New proofs for Neel Krishnaswami’s ssa-v2, §§4.10 and 6.4 of lab-assertions.md.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.VectorTypicality

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

private theorem standard_sound {j : Judg (model N) (effects N)}
    (h : Der (specs N) (effects N) j) : j.Valid :=
  h.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim)

/-- Discharge the entire region-equation slot using the vector semantics. -/
theorem Proofs.instance_valid {l : sig.LTy} {L : LTyR (model N) Γ l}
    {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ}
    (h : Instance L r s P) : EqReg L r s P := by
  cases h with
  | replace hc hn hp hq hr =>
    exact replace_then hp hq (standard_sound hc) hn (standard_sound hr).typ

/-- All judgements of the extended system are sound on the original
standard model, including recursive terms and substitutions. -/
theorem Proofs.sound {j : Judg (model N) (effects N)}
    (h : Der (vectorSpecs N) (effects N) j) : j.Valid := by
  exact h.sound (Sg := vectorSpecs N) equivariant noInvent Heap.w1 w2 specs_valid
    (fun _ _ _ _ h => Proofs.instance_valid h)

private theorem subst_assn (P : Assn (model N) Γ) : P.substS (.id Γ) = P :=
  Assn.ext fun γ => congrArg P.sat (Model.substEnv_id _ γ)

private theorem subst_region {l : sig.LTy} {K : sig.CTy} (r : RTm (model N) Γ l K) :
    r.subst (.id Γ) = r := by
  induction r <;> simp only [RTm.subst, Subst.lift_id, Tm.subst_id, subst_assn, *]

theorem Proofs.star_emp (P : Assn (model N) Γ) : P.star .emp = P := by
  apply Assn.ext
  intro γ
  apply Set.ext
  intro w
  constructor
  · rintro ⟨p, g, hp, rfl, hj⟩
    exact join_func hj (join_emp p) ▸ hp
  · exact fun hw => ⟨w, emp, hw, rfl, join_emp w⟩

private theorem subst_label {l : sig.LTy} (L : LTyR (model N) Γ l) :
    (L.substS (.id Γ)).star .emp = L := by
  induction L with
  | arr A U φ =>
    let V := U.map (fun δ : (model N).env (A :: Γ) => ((model N).substEnv (.id Γ) δ.1, δ.2))
      (fun π δ => by
        change ((model N).substEnv _ (π • δ.1), π • δ.2) = _
        rw [Model.substEnv_smul]; rfl)
    have he : V = U := Assn.ext fun ⟨γ, a⟩ =>
      congrArg (fun δ => U.sat (δ, a)) (Model.substEnv_id _ γ)
    change LTyR.arr A (V.star .emp) φ = _
    rw [Proofs.star_emp, he]
  | prod L M h k => exact congrArg₂ LTyR.prod h k
  | top => rfl

/-- Apply the written rule in the original judgement via its substitution
and frame rule, with the identity substitution and empty frame. -/
theorem Proofs.derive {l : sig.LTy} {L : LTyR (model N) Γ l}
    {r s : RTm (model N) Γ l .reg} {P : Assn (model N) Γ}
    (h : Instance L r s P) : Der (vectorSpecs N) (effects N) (.eqReg L r s P) := by
  have he := Der.ax (Sg := vectorSpecs N) (𝓔 := effects N) (.id Γ) Assn.emp h
  rwa [subst_label, subst_region, subst_region, subst_assn, Proofs.star_emp] at he

end SSA.VectorTypicality
