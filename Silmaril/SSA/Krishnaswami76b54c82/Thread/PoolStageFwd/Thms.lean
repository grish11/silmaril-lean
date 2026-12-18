module

public import Silmaril.SSA.Krishnaswami2cf150ea.Thread.PoolValidLoop.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwdRun.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwd
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (SafeActs)
open _root_.SSA.V79f482db.SC.Pool (GivenChainOk)
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem UnifHypR.rounds {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    (H : UnifHypR M sem J J' sd c c' τ) (n : ℕ) :
    UnifHypR M sem J J' sd (Tree.rounds c n) (Tree.rounds c' n) τ :=
  UnifHypR.proof_rounds H n

theorem sfw_tEq (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ) {G : Finset 𝔸}
    (hsdG : sd ⊆ G) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z : Y ⊕ A) :
    Sum.map id τ (π • z) = π • Sum.map id τ z :=
  proof_sfw_tEq H hsdG π hπ z

theorem sfw_dEq (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ) {G : Finset 𝔸}
    (hsdG : sd ⊆ G) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z : Y ⊕ A) :
    Tree.go c (π • z) = π • Tree.go c z :=
  proof_sfw_dEq H hsdG π hπ z

theorem JrOf.smul
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {G : Finset 𝔸} (hsdG : sd ⊆ G) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) {z : Y ⊕ A}
    {p : Part 𝔸 W Fml} (h : JrOf G (Machine.namesPost J₀) z p) :
    JrOf G (Machine.namesPost J₀) (π • z) (π • p) :=
  JrOf.proof_smul hJ₀ hsdG π hπ h

theorem RsOf.smul (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {G : Finset 𝔸} (hsdG : sd ⊆ G) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a) (z' : Y ⊕ A')
    (p : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y)
    (h : RsOf G (Machine.namesPost J₀) c τ z' p u) :
    RsOf G (Machine.namesPost J₀) c τ (π • z') (π • p) (π • u) :=
  RsOf.proof_smul H hJ₀ hsdG π hπ z' p u h

theorem fwdHyp_stage (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {F : E.Q → Prop} (hsdG : sd ⊆ G) (hB : BackHyp M sem E own G)
    (hT : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    FwdHyp M sem E own G (RsOf G (Machine.namesPost J₀) c τ) F (Sum.map id τ)
      (Tree.go c) (JrOf G (Machine.namesPost J₀)) :=
  proof_fwdHyp_stage H hJ₀ hsdG hB hT hFeq

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 A'] in
theorem sfw_safeActs {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (h : ¬ LFault M sem D σ) : SafeActs M σ :=
  proof_sfw_safeActs h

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

end SSA.V76b54c82.SC.Pool
