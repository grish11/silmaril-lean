module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolStageFwdRun.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolStageFwd

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwd
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V76b54c82.SC.Pool (BackHyp JrOf RsOf StageFwdInfOk StageRealOk StageSplitOk)
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk)
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem stageFwdInfOk_of {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hH : ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G →
      sd ⊆ G →
      (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
        E.move q B N l acc q' → N = B) →
      ∃ (own : W → Finset 𝔸), BackHyp M sem E own G ∧ PEHyp M sem own ∧
        GivenChainOk (X := Y ⊕ A') M sem (fun _ => ∅) own ∧
        ∀ (E' : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E'.Q] (G' : Finset 𝔸)
          (Rs' : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F' : E'.Q → Prop)
          (Jr' : Y ⊕ A → Part 𝔸 W Fml → Prop),
          FwdStepOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr' ∧
          FwdMoveOk M sem E' own G' Rs' F' (Sum.map id τ) (Tree.go c) Jr')
    (hrun : ∀ (m : ℕ) (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
      (own : W → Finset 𝔸) (G : Finset 𝔸),
      FwdRunOk M sem E own G (RsOf G (Machine.namesPost J₀) c τ) (fun _ => False)
        (JrOf G (Machine.namesPost J₀)) (Machine.namesPost J₀) J' sd
        (Tree.rounds c (m + 1)) (Tree.rounds c' (m + 1)) τ)
    (hsplit : StageSplitOk M sem J₀ J' sd c c' τ) (hreal : StageRealOk M sem J₀ J' sd c c' τ)
    (hcont : FwdContInlOk M sem τ (Tree.go c)) :
    StageFwdInfOk M sem J₀ J' sd c c' τ :=
  proof_stageFwdInfOk_of hH hrun hsplit hreal hcont

end

end SSA.V7f394f5c.SC.Pool
