module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KOpq.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KOpq
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V79f482db.SC.Pool (Env.roundEnv)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (OpaqueRd roundF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_opq_step {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {A : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] [Nominal 𝔸 A] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q]
    {F : E.Q → Prop} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {e e' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F) (Tree.go c)).Q}
    (hO : OpaqueRd M sem F c e r)
    (hs : (sys M sem (Env.goOn M sem E F (Tree.go c))).step e e') :
    ∃ r', (sys M sem (Env.goOn M sem (Env.roundEnv M sem E F) (roundF M sem E F)
        (Tree.go c))).step r r' ∧ OpaqueRd M sem F c e' r' := by
  obtain ⟨ρ, B, gB, hsp, hbj, hsub, hpool, hrest⟩ := hO
  obtain ⟨rD, rσ, rq⟩ := r
  cases hs with
  | @mk D σ σ' q t B₀ N z hF hst hd =>
    obtain ⟨ρ₀, g, o⟩ := q
    simp only at hsub hpool hrest hsp hbj
    subst hpool hrest
    refine ⟨(rD ∪ N ∪ supp z.1, σ', _), EStep.mk (z := z) hF hst ?_, ρ, B, gB, hsp, hbj, ?_, rfl, rfl⟩
    · exact Finset.disjoint_of_subset_right (Finset.union_subset_union hsub (Finset.Subset.refl _)) hd
    · exact Finset.union_subset_union (Finset.union_subset_union hsub (Finset.Subset.refl _))
        (Finset.Subset.refl _)

end

end SSA.V76b54c82.SC.Pool
