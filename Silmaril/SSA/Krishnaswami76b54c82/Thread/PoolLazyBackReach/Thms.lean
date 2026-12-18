module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackOk.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackReach

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackReach
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (SafeActs lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInvAt Env.lazyOf ShownAt)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem back_reach_gh (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    ∀ gh₀ : BkGh 𝔸,
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → w.2.1.out = FMap.empty) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → SafeActs M w.2.1) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → ShownAt M sem E G Rs F w.2.2) →
    Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2 →
    BackInvAt M sem E own G Rs F (u, gh₀) →
    PrAt bs (lzOf v.2.2) →
    PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F dz bs gh₀ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
          LzBackT M sem E F dz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
            (lzOf v.2.2) D'' σ'' x'' :=
  proof_back_reach_gh H hdz hR

theorem back_reach (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v)
    (hout : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → w.2.1.out = FMap.empty)
    (hsafe : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → SafeActs M w.2.1)
    (hsh : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → ShownAt M sem E G Rs F w.2.2)
    (hK : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs F (u, ⟨∅⟩))
    (hpr : PrAt bs (lzOf v.2.2)) :
    PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F dz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
          LzBackT M sem E F dz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
            (lzOf v.2.2) D'' σ'' x'' :=
  proof_back_reach H hdz hR hout hsafe hsh hK hI hpr

end

end SSA.V76b54c82.SC.Pool
