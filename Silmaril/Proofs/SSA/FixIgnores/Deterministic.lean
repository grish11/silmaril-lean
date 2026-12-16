module

public import Silmaril.Proofs.SSA.FixIgnores.Simulation

@[expose] public section

namespace Silmaril.SSA.FixIgnores.Proofs

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}

section Progress

open Machine

variable {S₀ : ActSig} [∀ a, Nominal 𝔸 (S₀.Arg a)] [∀ a, Nominal 𝔸 (S₀.Ret a)]
    {M : Machine 𝔸 S₀ W} {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {c d : X → Tree S₀.R (Y ⊕ X)} {m : X → Tree S₀.R X}
    {K : Set (Y × W)} {J : Set (X × W)} {D : Finset 𝔸} {g w : W} {x : X}

/-- Only progress of the body is needed here. On a recursive exit the
change of state can always return, even if its coarse effect lacks nb. -/
theorem hat_progress (H : M.SimHyp c d m K J J g D) (good : M.SimGood J g x w)
    (hc : M.Diverges (c x) w ∨ ∃ o, M.ExitsTo (c x) w o) :
    M.Diverges (Tree.bind (c x) (hat m)) w ∨ ∃ o, M.ExitsTo (Tree.bind (c x) (hat m)) w o := by
  rcases hc with div | ⟨_, _, _, _, ex, _⟩
  · exact .inl (div.bind_left H.hE H.hats)
  right
  obtain ⟨B, u, v, hu, _, hB⟩ := ex.exists_rep_disjoint H.hE D
  cases u with
  | inl y =>
    have hr : M.ExitsTo (hat m (.inl y)) v (Res.mk ∅ (.inl y, v)) := ⟨_, _, _, .ret _ _, rfl⟩
    exact ⟨_, ExitsTo.bind H.hE H.hI H.hats ⟨_, _, _, hu, rfl⟩ hB hr⟩
  | inr y =>
    obtain ⟨_, _, _, hm, _⟩ := H.m_exit (H.good_next good hu hB)
    exact ⟨_, H.hat_exit hu hB hm⟩

end Progress

variable {P Q : Assn I (A :: Γ)} {L : LTyR I Γ l} {K : LTyR I Γ k}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hd : Precise Q)
include hE hI hW1 hW2 hd

theorem simulate_det {m : Mode} {φ : Fx}
    (ht : ValidLab m ((LTyR.prod K (inv P Q)).set Fx.one) t ((inv P Q).set φ))
    (det : φ.det) (eq : AgreeLab (onBack Q t) (hv Q (onBack Q t)) (inv P Q))
    (γ : I.env Γ) (x : I.ty A) :
    I.M.Agree (Tree.dagger (t.den γ) x)
      (Tree.bind ((entry Q).den γ x) (Tree.dagger ((onBack Q t).den γ))) ((inv P Q).at γ x) := by
  intro h hh g w hj
  let D : Finset 𝔸 := supp γ ∪ supp g ∪ supp x
  have hγ : supp γ ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have hg : supp g ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have H := setup hE hI hW1 hW2 hd ((typLab_set_iff _ _).mp ht.typ) eq γ g D hγ hg
  have hc : ∀ y v, I.M.SimGood ((inv P Q).post γ) g y v → I.M.OneOut (t.den γ y) v := by
    rintro y v ⟨f, j, hy⟩
    exact (validLab_one_iff.mp ht γ y).2.2.1 det f hy g v j
  refine H.out_eq (extend_support hγ (K.supports_post γ)) (H.stepT_det hc ?_)
    Finset.subset_union_right hh hj
  intro y v good
  rw [den_onBack]
  apply hat_progress H good
  rcases (hc y v good).2 with ⟨div, _⟩ | ⟨o, ex, _⟩
  · exact .inl div
  · exact .inr ⟨o, ex⟩

theorem fix_ignores_det {m : Mode} {φ : Fx}
    (hs : TypLab L s K)
    (ht : ValidLab m ((LTyR.prod K (inv P Q)).set Fx.one) t ((inv P Q).set φ))
    (det : φ.det) (eq : AgreeLab (onBack Q t) (hv Q (onBack Q t)) (inv P Q)) :
    EqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q) :=
  finish hE hI hW1 hW2 hd hs ((typLab_set_iff _ _).mp ht.typ)
    (simulate_det hE hI hW1 hW2 hd ht det eq)

end Silmaril.SSA.FixIgnores.Proofs
