module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Defs
public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStage
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (tkn)
open _root_.SSA.V6807f849.SC.Pool (LibOk)
open _root_.SSA.Ve4af7af9.SC.Pool (LibJoinF)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

structure LFirst (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (G D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸)
    (p : Part 𝔸 W Fml) (ot : Option Fml) (o : LibSt 𝔸 S W Fml Y E.Q) : Prop where
  gD : G ⊆ D
  start : Start (Env.liberal M sem E F) D T t p ot o
  stop : StopOk sem (fun _ => (∅ : Set (Part 𝔸 W Fml))) ot
  fit : Fits sem (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) p ot)
    ((Env.liberal M sem E F).part o)
  lib : LibOk E G o
  thr : t ∉ o.pool.pool.dom ∪ o.pool.out.dom ∪ o.priv
  tkFree : Disjoint (tkn ((Env.liberal M sem E F).part o)) o.free
  oldTok : ∀ z : Part 𝔸 W Fml,
    FitsAt sem (Cfg.one T t (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) p ot)
      ((Env.liberal M sem E F).part o) z → Disjoint (tkn z) o.priv
  freeD : o.free ⊆ D

structure LBdry (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop) (G : Finset 𝔸)
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') (s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸)
    (a : A) (p : Part 𝔸 W Fml) (ot : Option Fml) (o : LibSt 𝔸 S W Fml Y E.Q) : Prop where
  first : LFirst M sem E F G D T t p ot o
  mem : (a, p) ∈ J D
  sup : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)
  conf : ∃ s₀ : Finset 𝔸,
    Supports (↑s₀ : Set 𝔸) (Cfg.one T t (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') p ot) ∧
      Disjoint s₀ o.free
  link : ∃ (π : FinPerm 𝔸) (m : Cfg 𝔸 S W Fml Y),
    LibJoinF M sem E G π (D, Cfg.one T t (Tree.dagger c' (τ a)) p ot, o) s m

def StageInfOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  (∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀) →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ Machine.namesPost J₀ D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸), E.Named G → sd ⊆ G →
    (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B) →
    ∀ (s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A)
      (p : Part 𝔸 W Fml) (ot : Option Fml) (o : LibSt 𝔸 S W Fml Y E.Q),
      LBdry M sem E (fun _ => False) G (Machine.namesPost J₀) c' τ s D T t a p ot o →
      (sys M sem (Env.liberal M sem E fun _ => False)).Inf
        (D, Cfg.one T t (Tree.dagger c a) p ot, o) →
      (sys M sem E).Inf s ∨
        ∃ (s₁ s₂ s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (T₂ : Tbl 𝔸 W Fml)
          (t₂ : 𝔸) (a₂ : A) (p₂ : Part 𝔸 W Fml) (ot₂ : Option Fml)
          (o₂ : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem E).Reach s s₁ ∧ (sys M sem E).move s₁ true s₂ ∧
          (sys M sem E).Reach s₂ s₃ ∧
          LBdry M sem E (fun _ => False) G (Machine.namesPost J₀) c' τ s₃ D₂ T₂ t₂ a₂ p₂ ot₂
            o₂ ∧
          (sys M sem (Env.liberal M sem E fun _ => False)).Inf
            (D₂, Cfg.one T₂ t₂ (Tree.dagger c a₂) p₂ ot₂, o₂)

def LibFut (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q) : Prop :=
  (SSA.V6807f849.Sys.live (sys M sem (Env.liberal M sem E F))).Inf v ∨
    ∃ v', (sys M sem (Env.liberal M sem E F)).Reach v v' ∧ (v'.2.1.AtBot ∨ v'.2.2.pool.AtBot)

def StageDivOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J₀ : Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)) (sd : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))
    (τ : A → A') : Prop :=
  UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ →
  (∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀) →
  (∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
    (a, p) ∈ Machine.namesPost J₀ D →
    LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) →
  ∀ (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (F : E.Q → Prop),
    E.Named G → sd ⊆ G →
    (∀ (q : E.Q) (B N : Finset 𝔸) (l : MvLbl 𝔸 W Fml Y) (acc : Bool) (q' : E.Q),
      E.move q B N l acc q' → N = B) →
    (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) →
    (∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q') →
    (∀ q B N l q', ¬ E.move q B N l true q') →
    ∀ (s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D : Finset 𝔸) (T : Tbl 𝔸 W Fml) (t : 𝔸) (a : A)
      (p : Part 𝔸 W Fml) (ot : Option Fml) (o : LibSt 𝔸 S W Fml Y E.Q),
      LBdry M sem E F G (Machine.namesPost J₀) c' τ s D T t a p ot o →
      (∃ v, (sys M sem (Env.liberal M sem E F)).Reach (D, Cfg.one T t (Tree.dagger c a) p ot, o) v ∧
        F v.2.2.env ∧ LibFut M sem E F v) →
      DivF M sem E F s ∨
        ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸) (T₂ : Tbl 𝔸 W Fml)
          (t₂ : 𝔸) (a₂ : A) (p₂ : Part 𝔸 W Fml) (ot₂ : Option Fml)
          (o₂ : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem E).Reach s s₃ ∧ F s₃.2.2 ∧
          LBdry M sem E F G (Machine.namesPost J₀) c' τ s₃ D₂ T₂ t₂ a₂ p₂ ot₂ o₂ ∧
          LibFut M sem E F (D₂, Cfg.one T₂ t₂ (Tree.dagger c a₂) p₂ ot₂, o₂) ∧
          (F s.2.2 → ∃ s₁ s₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q,
            (sys M sem E).Reach s s₁ ∧ (sys M sem E).step s₁ s₂ ∧ (sys M sem E).Reach s₂ s₃)

end

end SSA.V76b54c82.SC.Pool
