module

public import Silmaril.SSA.HeapTypicality.Blocks.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Graph
import Silmaril.Proofs.SSA.HeapTypicality.Local

/-! Derive the one-name normal form using the pinned rule `Der.replace`. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {d n : ℕ}
  {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)} {r : RTm (model N) Γ (.arr A) .reg}
  {Q : Assn (model N) (A :: .base .loc :: Γ)}

private theorem ssubst_id (hr : Block A d n r) : r.ssubst .stoup = r := by
  induction hr <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private theorem star_emp : P.star .emp = P := by
  apply Assn.ext
  intro γ
  apply Set.ext
  intro w
  constructor
  · rintro ⟨h, g, hh, rfl, hj⟩
    exact join_func hj (join_emp h) ▸ hh
  · exact fun hw => ⟨w, emp, hw, rfl, join_emp w⟩

private theorem det_pre (hp : Exact P) (γ : (model N).env Γ) :
    ((P.wk (A := .unit)).fam γ).Determinate := by
  intro w w₁ p₁ w₂ p₂ a₁ a₂ hj hj' h₁ h₂
  obtain rfl := hp γ h₁ h₂
  exact ⟨rfl, join_cancel hj hj'⟩

private theorem typed_spec (hp : Exact P)
    (hu : ∀ γ y a u, u ∈ Q.sat ((γ, y), a) → u ∈ U.sat (γ, a)) :
    Der (specs N) (effects N) (.reg .part (.arr A U .one) (RTm.specTm P Q) (P.star .emp)
      (Fx.detNb.both (Fx.detNb.both (Fx.none.both Fx.one)))) := by
  refine .exhale (𝓔 := effects N) (P := P.wk) (F := .emp)
    (ε := Fx.detNb.both (Fx.none.both Fx.one)) .unit (det_pre hp) ?_
  refine .new (𝓔 := effects N) (ε := Fx.none.both Fx.one) ?_
  refine .inhale (𝓔 := effects N) (ε := Fx.one) ?_
  refine .conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_
  rintro ⟨⟨⟨γ, t⟩, y⟩, a⟩ w ⟨h, g, hh, hg, hj⟩
  obtain rfl : g = emp := hg.1.1
  have hw := join_func hj (join_emp h)
  subst w
  change h ∈ Q.sat ((model N).renEnv Ren.wk.lift.lift (((γ, t), y), a)) at hh
  rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at hh
  change h ∈ U.sat (γ, (model N).val (Γ := A :: .base .loc :: .unit :: Γ) (.var .z) (((γ, t), y), a))
  simpa only [Model.val, Model.var] using hu γ y a h hh

private theorem typed_eta :
    Der (specs N) (effects N)
      (.lab .part (.arr A U .one) (.lam (RTm.exit (.var .z))) (.arr A U .one)) := by
  refine .lam (𝓔 := effects N) (ε := Fx.one) (.conseq (.app .stoup (.var .z) (Fx.one_le _)) ?_)
  rintro ⟨γ, a⟩ w hw
  change w ∈ U.sat (γ, (model N).val (.var .z) (γ, a))
  simpa only [Model.val, Model.var] using hw

private theorem normalize_to (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U)
    (hq : NoChoice Q) (hu : ∀ γ y a u, u ∈ Q.sat ((γ, y), a) → u ∈ U.sat (γ, a))
    (hv : LocalPost n r P ((Q.ren Ren.swap).and Assn.fresh₂).ex) (φ : Fx) :
    Der (specs N) (effects N) (.eqReg (.arr A U φ) r (RTm.specTm P Q) P) := by
  refine .effEq (L := .arr A U .one) ?_ rfl
  have ht := (block_total hr hp ok).forgetReg
  have hj := Der.sletReg (typed_eta (U := U)) ht
  have hb : Der (specs N) (effects N) (.eqReg (.arr A U .one) (.slet .stoup r) r P) := by
    have hs := ssubst_id hr
    have h := Der.stoupBetaReg (Der.sletReg .stoup ht) (hs.symm ▸ ht)
    rwa [hs] at h
  have he := Der.congSletReg (Der.arrEta (t := .stoup) (typed_eta (U := U)) .stoup) ht.reflReg
  refine .transReg (.symmReg (.transReg he hb)) ?_
  have hc := block_total hr hp hv
  have hrep := Der.replace (Q := Q) (F := Assn.emp) (RTm.exit (.var .z)) hc trivial hp hq
    (fun y => ⟨y, rfl⟩) ((star_emp (P := P)).symm ▸ hj) (typed_spec hp hu)
  rwa [star_emp] at hrep

theorem normalize (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U)
    (hb : OneLive n r P) (φ : Fx) :
    ∃ Q : Assn (model N) (A :: .base .loc :: Γ), NoChoice Q ∧
      (∀ γ y a u, u ∈ Q.sat ((γ, y), a) ↔ Graph r P U γ y a u) ∧
      Der (specs N) (effects N) (.eqReg (.arr A U φ) r (RTm.specTm P Q) P) := by
  obtain ⟨Q, hq, he, hv⟩ := graph_exists hr hp ok hb
  exact ⟨Q, hq, he, normalize_to hr hp ok hq (fun _ _ _ _ h => ((he _ _ _ _).mp h).2) hv φ⟩

theorem complete {s : RTm (model N) Γ (.arr A) .reg} {d' n' : ℕ} {φ : Fx}
    (hr : Block A d n r) (hs : Block A d' n' s) (hp : Exact P) (hb : OneLive n r P)
    (h : EqReg (.arr A U φ) r s P) :
    Der (specs N) (effects N) (.eqReg (.arr A U φ) r s P) := by
  obtain ⟨tr, ts, ha⟩ := eqReg_iff.mp h
  have ok := local_of_typ (n := n) tr
  obtain ⟨Q, hq, he, hv⟩ := graph_exists hr hp ok hb
  have hu : ∀ γ y a u, u ∈ Q.sat ((γ, y), a) → u ∈ U.sat (γ, a) :=
    fun _ _ _ _ h => ((he _ _ _ _).mp h).2
  have hd := sound (block_total hr hp hv)
  have ht : TypReg (.arr A ((Q.ren Ren.swap).and Assn.fresh₂).ex .one) s P :=
    fun γ => ((hd γ).1.1).of_agree (ha γ)
  exact .transReg (normalize_to hr hp ok hq hu hv φ)
    (.symmReg (normalize_to hs hp (local_of_typ ts) hq hu (local_of_typ ht) φ))

end SSA.HeapTypicality.Proofs
