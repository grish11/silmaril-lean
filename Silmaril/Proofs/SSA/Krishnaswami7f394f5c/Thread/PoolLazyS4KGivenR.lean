module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGiven.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGivenR.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KGivenR
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V79f482db.SC.Pool (StepDark sdDark)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {L : SSA.Pool.Env 𝔸 W Fml X}

theorem proof_sdDark_move_of {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X}
    (n : 𝔸)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸} {acc : Bool}
    (h : (sdSys M sem L).move v acc v') : (sdDark M sem L n).move v acc v' := h

theorem proof_sdDark_step_of {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X}
    (n : 𝔸)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdSys M sem L).step v v') (hd : StepDark n v v') : (sdDark M sem L n).step v v' :=
  ⟨h, hd⟩

theorem proof_sdDark_reach_of_moves (n : 𝔸) (acc : Bool)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun a b => (sdSys M sem L).move a acc b) v v') :
    (sdDark M sem L n).Reach v v' := by
  induction h with
  | refl => exact Sys.Reach.refl _
  | tail _ hm ih => exact ih.trans (Sys.Reach.move (proof_sdDark_move_of n hm))

theorem proof_sdDark_reach_of_answer (n : 𝔸)
    {v s v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸} {acc : Bool}
    (h₁ : (sdSys M sem L).move v acc s)
    (h₂ : Relation.ReflTransGen (fun a b => (sdSys M sem L).move a false b) s v') :
    (sdDark M sem L n).Reach v v' :=
  (Sys.Reach.move (proof_sdDark_move_of n h₁)).trans (proof_sdDark_reach_of_moves n false h₂)

theorem proof_sdDark_reach_of_sd (n : 𝔸)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen
      (fun a b => ((sdSys M sem L).step a b ∧ StepDark n a b) ∨ ∃ acc, (sdSys M sem L).move a acc b)
      v v') :
    (sdDark M sem L n).Reach v v' := by
  induction h with
  | refl => exact Sys.Reach.refl _
  | tail _ hab ih =>
    rcases hab with ⟨hs, hd⟩ | ⟨acc, hm⟩
    · exact ih.trans (Sys.Reach.step (proof_sdDark_step_of n hs hd))
    · exact ih.trans (Sys.Reach.move (proof_sdDark_move_of n hm))

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem proof_s4GivenReachOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4GivenReachOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls r hFr p hp n hN D₁ σ₁ σ₂ σ₃ q₁ g₂ g₃ PL₁ PT₁ PL₂ PT₂ lb hR hch hmv hfit htk
  obtain ⟨sp, hsup, hpp, htsp, hosp, hnsp, hnD, hrun⟩ := hN
  obtain ⟨hG, hSup, hJ⟩ := hFr.startJ p hp
  have hO := hFr.i1 p hp
  have hle := H.prem p.1.1.D p.1.1.x p.1.1.p (hFr.sdG.trans hG) hSup hJ
  exact H.gc H.pe _ p.1.1.D p.1.1.D _ _ p.1.1.p p.1.1.T t p.1.1.o _ sp n D₁ σ₁ σ₂ σ₃ q₁ g₂ g₃
    _ _ PL₂ PT₂ lb hle (Finset.Subset.refl _) hO.start (stopOk_empty _) hO.fit0 hsup hpp htsp hosp
    hnD hnsp (hrun.trans hR) hch hmv hfit htk

theorem proof_s4GivenOk_of_reach {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (h : S4GivenReachOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4GivenOk M sem E own G Rs F Jr J J' sd c c' τ := by
  intro H t ot u Ls r hFr p hp n hN σ₂ σ₃ g₂ g₃ PL₂ PT₂ lb hch hmv hfit htk
  exact h H t ot u Ls r hFr p hp n hN p.2.l.1 p.2.l.2.1 σ₂ σ₃ p.2.l.2.2 g₂ g₃ p.2.PL p.2.PT
    PL₂ PT₂ lb (Sys.Reach.refl _) hch hmv hfit htk

end

end SSA.V7f394f5c.SC.Pool
