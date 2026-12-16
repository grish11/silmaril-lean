module

public import Silmaril.Proofs.SSA.FixIgnores.Simulation
public import Silmaril.Proofs.SSA.FixIgnores.Reset

@[expose] public section

namespace Silmaril.SSA.FixIgnores.Proofs

open _root_.SSA SSA.Nom SSA.SepAlg SSA.Ref
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {A : S.Ty}

section Divergence

open Machine

universe u
variable {α : Type*} [DecidableEq α] [Infinite α] {Ω : Type u} [NomSepAlg α Ω]
    {S₀ : ActSig.{u}} [∀ a, Nominal α (S₀.Arg a)] [∀ a, Nominal α (S₀.Ret a)]
    {M : Machine α S₀ Ω} {X Y Z : Type u} [Nominal α X] [Nominal α Y] [Nominal α Z]
    {c : X → Tree S₀.R (Y ⊕ X)} {d : Z → Tree S₀.R (Y ⊕ Z)} {m : X → Tree S₀.R Z}
    {K : Set (Y × Ω)} {U : Set (X × Ω)} {V : Set (Z × Ω)} {D : Finset α} {g : Ω}

/-- A sufficient alternative to either determinism condition in §3.11.
Transfer a continuing exit of a divergent source run to the *given*
successor. Restricted representatives may differ by a permutation fixing D. -/
theorem step_each (H : M.SimHyp c d m K U V g D)
    (each : ∀ x w, M.SimGood U g x w → ∀ B z v, M.Exits (m x) w B z v → Disjoint B D →
      M.out (Tree.bind (c x) (hat m)) w = M.out (d z) v) :
    ∀ z v, M.SimT c m U g D z v → M.Diverges (d z) v ∨
      ∃ B z' v', M.Exits (d z) v B (.inr z') v' ∧ Disjoint B D ∧ M.SimT c m U g D z' v' := by
  rintro z v ⟨x, w, B, good, div, ex, hB⟩
  obtain ⟨eqEx, eqDiv⟩ := (out_eq_iff'.mp (each x w good B z v ex hB)).2 (H.sim_iff good).1
  rcases div.unfold with now | ⟨B₁, x', w', next, hB₁, later⟩
  · exact .inl (eqDiv.mp (now.bind_left H.hE H.hats))
  · right
    have good' := H.good_next good next hB₁
    obtain ⟨B₂, z', v', ex', hB₂⟩ := H.m_exit good'
    obtain ⟨_, _, _, h, e⟩ := (eqEx _).mp (H.hat_exit next hB₁ ex')
    obtain ⟨N, y, u, hy, e', hN⟩ := h.exists_rep_disjoint H.hE D
    obtain ⟨π, hπ, fixes, _, _⟩ := Res.exists_perm_of_mk_eq (e.trans e') D
      (Finset.disjoint_union_left.mpr ⟨hB₁, hB₂⟩) hN
    have ey : (Sum.inr (π • z') : Y ⊕ Z) = y := congrArg Prod.fst hπ
    have eu : π • v' = u := congrArg Prod.snd hπ
    subst y
    subst u
    exact ⟨N, π • z', π • v', hy, hN, H.simT_smul fixes ⟨x', w', B₂, good', later, ex', hB₂⟩⟩

end Divergence

variable {P Q : Assn I (A :: Γ)} {L : LTyR I Γ l} {K : LTyR I Γ k}
    {s : RTm I Γ l (.lab k)} {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))}
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) (hd : Precise Q)
include hE hI hW1 hW2 hd

theorem simulate (ht : TypLab (.prod K (inv P Q)) t (inv P Q))
    (eq : AgreeLab (onBack Q t) (hv Q (onBack Q t)) (inv P Q))
    (γ : I.env Γ) (x : I.ty A) :
    I.M.Agree (Tree.dagger (t.den γ) x)
      (Tree.bind ((entry Q).den γ x) (Tree.dagger ((onBack Q t).den γ))) ((inv P Q).at γ x) := by
  intro h hh g w hj
  let D : Finset 𝔸 := supp γ ∪ supp g ∪ supp x
  have hγ : supp γ ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have hg : supp g ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have H := setup hE hI hW1 hW2 hd ht eq γ g D hγ hg
  refine H.out_eq (extend_support hγ (K.supports_post γ)) (step_each H ?_)
    Finset.subset_union_right hh hj
  intro y u good B z v ex hB
  obtain ⟨q, j, hq⟩ := H.good_m good ex hB
  obtain ⟨p, i, hp⟩ := good
  rw [← congrFun (den_onBack Q t γ) y]
  exact (eq γ y p hp g u i).trans
    ((out_reset hE hI hW1 hd (onBack Q t) ex).trans (eq γ z q hq g v j).symm)

theorem fix_ignores (hs : TypLab L s K) (ht : TypLab (.prod K (inv P Q)) t (inv P Q))
    (eq : AgreeLab (onBack Q t) (hv Q (onBack Q t)) (inv P Q)) :
    EqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q) :=
  finish hE hI hW1 hW2 hd hs ht (simulate hE hI hW1 hW2 hd ht eq)

end Silmaril.SSA.FixIgnores.Proofs
