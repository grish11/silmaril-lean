module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackPath.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackReach.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFut.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolStageBackFut

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageBackFut
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs bdPerm lzOf)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (LibOk)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv BackInvAt BackStart Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem bk_cfg_atBot_smul {X : Type u} [Nominal 𝔸 X] (π : FinPerm 𝔸) {σ : Cfg 𝔸 S W Fml X}
    (h : σ.AtBot) : (π • σ).AtBot :=
  proof_bk_cfg_atBot_smul π h

theorem LzBackT.atBot_pool {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g gL gE : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} (hB : LzBackT M sem E F dz bs gh D σ g x D' σ' x')
    (hI : BackInv sem own G gh D σ x gL gE) (hb : σ.AtBot) : x'.pool.AtBot :=
  LzBackT.proof_atBot_pool hB hI hb

theorem LzBackT.atBot_rest {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} (hB : LzBackT M sem E F dz bs gh D σ g x D' σ' x')
    (hb : x.pool.AtBot) : σ'.AtBot :=
  LzBackT.proof_atBot_rest hB hb

theorem LzBackT.atBot_old {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} (hB : LzBackT M sem E F dz bs gh D σ g x D' σ' x')
    (hb : x.env.pool.AtBot) : x'.pool.AtBot :=
  LzBackT.proof_atBot_old hB hb

theorem back_fut_path (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w) (hinl : ∃ y, w.2.2 = Sum.inl y)
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v → SafeActs M v.2.1)
    (hK : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2)
    (hI : BackInvAt M sem E own G Rs F (u, ⟨∅⟩)) :
    ∃ bs : List (𝔸 × 𝔸), PrAt bs (lzOf u.2.2) ∧ PrAt bs (lzOf w.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F dz bs ⟨∅⟩ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem (Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
          LzBackT M sem E F dz bs gh w.1 w.2.1 ((Env.lazyOf M sem E G Rs F).part w.2.2)
            (lzOf w.2.2) D'' σ'' x'' ∧
          BackInvAt M sem E own G Rs F (w, gh) :=
  proof_back_fut_path H hdz hR hinl hout hsafe hK hI

theorem back_fut_start_ok {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    (H : BackHyp M sem E own G)
    (hdz : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ z, dz (π • z) = π • dz z)
    (hFeq : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (hS : BackStart M sem E own G Rs F D σ x)
    (hlo : Disjoint σ.pool.dom x.env.pool.out.dom)
    (hFut : (Sys.Fut (sys M sem (Env.lazyOf M sem E G Rs F))) (lzFQ₀ F) lzBQ₀ (D, σ, Sum.inl x))
    (hout : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (hsafe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1) :
    ∃ (bs : List (𝔸 × 𝔸)) (x' : LibSt 𝔸 S W Fml Y E.Q),
      PrAt bs x ∧
      LzBackT M sem E F dz bs ⟨∅⟩ D σ (shown x) x (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      Known (Env.liberal M sem E F) (D ∪ (bs.map Prod.snd).toFinset)
        ((bdPerm bs • x.pool).withTbl σ.toTbl) x' ∧
      x'.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      LibOk E G x' ∧
      ∃ v, (sys M sem (Env.liberal M sem E F)).Reach
          (D ∪ (bs.map Prod.snd).toFinset, (bdPerm bs • x.pool).withTbl σ.toTbl, x') v ∧
        F v.2.2.env ∧ LibFut M sem E F v :=
  proof_back_fut_start_ok H hdz hFeq hstuck hmk hS hlo hFut hout hsafe

end

end SSA.V76b54c82.SC.Pool
