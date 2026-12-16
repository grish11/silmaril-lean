module

public import Silmaril.SSA.Conservativity.Ghosts

public section

namespace SSA.Conservativity.Proofs

open Ref Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k : S.LTy} {p : S.CTy} {b : Bool}

theorem erase_subst {Δ : Ctx S} {r : CTm T Γ l p} {u : LTm S Γ l p}
    (h : r.erase = some u) (σ : Subst Γ Δ) : (r.subst σ).erase = some (u.subst σ) := by
  induction r generalizing Δ with
  | inhale A Q r ih | exhale A Q r ih | observe A Q r ih | new r ih =>
    simp only [CTm.subst, CTm.erase_inhale_eq_some_iff, CTm.erase_exhale_eq_some_iff,
      CTm.erase_observe_eq_some_iff, CTm.erase_new_eq_some_iff] at h ⊢
    rw [← LTm.wk_subst_lift]
    exact ih h σ.lift
  | pair _ _ ih ik | fix _ _ ih ik | case _ _ _ ih ik | slet _ _ ih ik =>
    simp only [CTm.erase, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, _, hy, rfl⟩ := h
    simp only [CTm.subst, CTm.erase, ih hx, ik hy, Option.bind_some, Option.map_some, LTm.subst]
  | fst _ ih | snd _ ih | lam _ ih | app _ _ ih | let_ _ _ ih | op _ _ _ ih | letpair _ _ ih =>
    simp only [CTm.erase, Option.map_eq_some_iff] at h
    obtain ⟨_, hx, rfl⟩ := h
    simp only [CTm.subst, CTm.erase, ih hx, Option.map_some, LTm.subst]
  | stoup | top | abort _ => cases Option.some.inj h; rfl
  | _ => simp [CTm.erase] at h

theorem erase_ren {Δ : Ctx S} {r : CTm T Γ l p} {u : LTm S Γ l p}
    (h : r.erase = some u) (ρ : Ren Γ Δ) : (r.ren ρ).erase = some (u.ren ρ) := by
  simpa only [CTm.subst_ofRen, LTm.subst_ofRen] using erase_subst h (Subst.ofRen ρ)

theorem erase_plug {Δ : Ctx S} {r s : CTm T Γ l .reg} (C : CCtx T Γ l Δ k p)
    (he : r.erase = s.erase) : (C.plug r).erase = (C.plug s).erase := by
  induction C <;> simp_all [CCtx.plug, CTm.erase]

end SSA.Conservativity.Proofs
