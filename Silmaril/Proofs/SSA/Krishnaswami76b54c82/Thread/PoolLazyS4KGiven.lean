module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4K.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KGiven.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KGiven
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_s4GivenOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4GivenOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls r hFr p hp n hN σ₂ σ₃ g₂ g₃ PL₂ PT₂ lb hch hmv hfit htk
  obtain ⟨sp, hsup, hpp, htsp, hosp, hnsp, hnD, hrun⟩ := hN
  obtain ⟨hG, hSup, hJ⟩ := hFr.startJ p hp
  have hO := hFr.i1 p hp
  have hle := H.prem p.1.1.D p.1.1.x p.1.1.p (hFr.sdG.trans hG) hSup hJ
  exact H.gc H.pe _ p.1.1.D p.1.1.D _ _ p.1.1.p p.1.1.T t p.1.1.o _ sp n _ _ σ₂ σ₃ _ g₂ g₃
    _ _ PL₂ PT₂ lb hle (Finset.Subset.refl _) hO.start (stopOk_empty _) hO.fit0 hsup hpp htsp hosp
    hnD hnsp hrun hch hmv hfit htk

end

end SSA.V76b54c82.SC.Pool
