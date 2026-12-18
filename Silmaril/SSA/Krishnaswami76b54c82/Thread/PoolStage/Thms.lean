module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4Inv.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStage.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStage

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStage
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem infs_of_stage {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hS : StageInfOk M sem J₀ J' sd c c' τ)
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)
    (hsdG : sd ⊆ G)
    (hT : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B)
    {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A}
    {p : Part 𝔸 W Fml} {ot : Option Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LBdry M sem E (fun _ => False) G (Machine.namesPost J₀) c' τ s D T t a p ot o)
    (hi : (sys M sem (Env.liberal M sem E fun _ => False)).Inf
      (D, Cfg.one T t (Tree.dagger c a) p ot, o)) :
    (sys M sem E).Inf s :=
  proof_infs_of_stage hS H hJ₀ hle hN hsdG hT hB hi

theorem divF_of_stage {J₀ : Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (hS : StageDivOk M sem J₀ J' sd c c' τ)
    (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hsdG : sd ⊆ G)
    (hT : ∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B)
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {a : A}
    {p : Part 𝔸 W Fml} {ot : Option Fml} {o : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LBdry M sem E F G (Machine.namesPost J₀) c' τ s D T t a p ot o)
    (hd : ∃ v, (sys M sem (Env.liberal M sem E F)).Reach
        (D, Cfg.one T t (Tree.dagger c a) p ot, o) v ∧ F v.2.2.env ∧ LibFut M sem E F v) :
    DivF M sem E F s :=
  proof_divF_of_stage hS H hJ₀ hle hN hsdG hT hF hstuck hmk hB hd

end

end SSA.V76b54c82.SC.Pool
