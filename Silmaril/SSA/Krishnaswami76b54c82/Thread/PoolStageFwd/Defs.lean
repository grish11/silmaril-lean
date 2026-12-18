module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwdRun.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageLink.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageFwd
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

abbrev idleRest : Cfg 𝔸 S W Fml Y := ⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩

def StaysG {Zr Q : Type u} (t : 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × Q) × Bool)) : Prop :=
  t ∈ v.2.1.pool.dom ∨ t ∈ v.2.1.out.dom ∨ t ∈ v.2.2.1.1.pool.dom

def StageSplitOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G → sd ⊆ G →
    (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B) →
    ∀ (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (ot : Option Fml)
      (o : LibSt 𝔸 S W Fml Y E.Q),
      LFirst M sem E (fun _ => False) G D T t p ot o →
      (a, p) ∈ Machine.namesPost J₀ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      ((sys M sem (Env.liberal M sem E fun _ => False)).into fun u => t ∈ u.2.1.pool.dom).Inf
        (D, Cfg.one T t (Tree.dagger c a) p ot, o) →
      ∃ m : ℕ, ((sys M sem ((Env.goOn M sem E (fun _ => False) (Tree.go c)).gate
          fun _ => False)).into (StaysG t)).Inf
        (D, Cfg.one T t (Tree.rounds c (m + 1) a) p ot,
          ((idleRest, (Env.liberal M sem E fun _ => False).part o, o), false))

def StageRealOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop),
    E.Named G → sd ⊆ G →
    (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B) →
    (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) →
    ∀ (ok : (Env.goOn M sem E F (Tree.go c)).Q → Prop)
      (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A) (p : Part 𝔸 W Fml) (ot : Option Fml)
      (o : LibSt 𝔸 S W Fml Y E.Q) (m : ℕ),
      LFirst M sem E F G D T t p ot o →
      (a, p) ∈ Machine.namesPost J₀ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      ∀ v v', ((sys M sem ((Env.goOn M sem E F (Tree.go c)).gate ok)).into (StaysG t)).Reach
        (D, Cfg.one T t (Tree.rounds c (m + 1) a) p ot,
          ((idleRest, (Env.liberal M sem E F).part o, o), false)) v →
      ((sys M sem ((Env.goOn M sem E F (Tree.go c)).gate ok)).into (StaysG t)).tr v v' →
      RealTrOk (JrOf G (Machine.namesPost J₀)) (v.1, v.2.1, v.2.2.1) (v'.1, v'.2.1, v'.2.2.1)

end

end SSA.V76b54c82.SC.Pool
