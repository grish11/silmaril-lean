module

public import Silmaril.Proofs.SSA.FixIgnores.Labels

@[expose] public section

namespace Silmaril.SSA.FixIgnores.Proofs

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem extend_support {D E : Finset 𝔸} {X : Type} [MulAction (FinPerm 𝔸) X] {x : X}
    (h : D ⊆ E) (hs : Supports (↑D : Set 𝔸) x) : Supports (↑E : Set 𝔸) x :=
  fun π hπ => hs π (fun a ha => hπ a (h ha))

theorem sum_support (K : LTyR I Γ k) (M : LTyR I Γ (.arr A)) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (sumPost (K.post γ) (M.post γ)) := by
  rw [← LTyR.post_prod]
  exact (LTyR.prod K M).supports_post γ

variable {P Q : Assn I (A :: Γ)} {L : LTyR I Γ l} {K : LTyR I Γ k}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hd : Precise Q)
include hE hI hW1 hW2 hd

/-- Supply all the frame and nominal support clauses of theory §3.11 from
the actual typing, precision and the equation on the modified body. -/
theorem setup (ht : TypLab (.prod K (inv P Q)) t (inv P Q))
    (eq : AgreeLab (onBack Q t) (hv Q (onBack Q t)) (inv P Q))
    (γ : I.env Γ) (g : W) (D : Finset 𝔸) (hγ : supp γ ⊆ D) (hg : supp g ⊆ D) :
    I.M.SimHyp (t.den γ) ((onBack Q t).den γ) ((entry Q).den γ)
      (K.post γ) ((inv P Q).post γ) ((inv P Q).post γ) g D := by
  let M := inv P Q
  have hQI := extend_support hγ (sum_support K M γ)
  have hIs := extend_support hγ (M.supports_post γ)
  have hsub : (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) ⊆ D := Finset.coe_subset.mpr hγ
  refine { hE := Machine.withGhost_equivariant (El := TyDen I.base) hE
           hI := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
           cs := (t.funSupports_den γ).mono hsub
           ds := ((onBack Q t).funSupports_den γ).mono hsub
           ms := ((entry Q).funSupports_den γ).mono hsub
           gs := hg, QI := hQI, QJ := hQI, Is := hIs, Js := hIs
           hc := ?_, hd := ?_, hm := entry_total (P := P) hE hI hW1 hW2 hd γ, sim := ?_ }
  · rw [← LTyR.post_prod]
    exact ht γ
  · rw [← LTyR.post_prod]
    exact typ_onBack hE hI hW1 hW2 hd ht γ
  · intro x
    have h := eq γ x
    rw [den_hv, congrFun (den_onBack Q t γ) x] at h
    exact h

/-- From c† ≈ H;d†, compose with the exit label, then use the same
equation under H and absorb the doubled havoc. -/
theorem finish (hs : TypLab L s K) (ht : TypLab (.prod K (inv P Q)) t (inv P Q))
    (sim : ∀ γ x, I.M.Agree (Tree.dagger (t.den γ) x)
      (Tree.bind ((entry Q).den γ x) (Tree.dagger ((onBack Q t).den γ))) ((inv P Q).at γ x)) :
    EqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q) := by
  have hc := typ_fix hE hI hW1 hs ht
  have hb := typ_fix hE hI hW1 hs (typ_onBack hE hI hW1 hW2 hd ht)
  have he : AgreeLab (.fix s t) (hv Q (.fix s (onBack Q t))) (inv P Q) := by
    intro γ x
    rw [den_hv]
    change I.M.Agree (Tree.bind (Tree.dagger (t.den γ) x) (s.den γ))
      (Tree.bind ((entry Q).den γ x)
        (fun y => Tree.bind (Tree.dagger ((onBack Q t).den γ) y) (s.den γ))) _
    rw [← Tree.bind_assoc]
    have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
    have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
    have hmd := FunSupports.bind ((entry Q).funSupports_den γ)
      (FunSupports.dagger ((onBack Q t).funSupports_den γ))
    rw [Set.union_self] at hmd
    refine Machine.Agree.bind hM hN ((FunSupports.dagger (t.funSupports_den γ)).apply x)
      (hmd.apply x) (s.funSupports_den γ) (s.funSupports_den γ) (K.supports_post γ)
      ?_ (sim γ x) (fun _ => Machine.Agree.refl _ _)
    refine Machine.Triple.dagger hM (t.funSupports_den γ) (K.supports_post γ)
      (sum_support K (inv P Q) γ) ?_ x
    rw [← LTyR.post_prod]
    exact ht γ
  have double := hv_congr hE hI hW1 hW2 hd he
  have idem := hv_idem hE hI hW1 hW2 hd hb
  have hu := validLab_none_iff.mpr hc
  exact ⟨hu, valid_hv hE hI hW1 hW2 hd hu, he.trans (double.trans idem).symm⟩

end Silmaril.SSA.FixIgnores.Proofs
