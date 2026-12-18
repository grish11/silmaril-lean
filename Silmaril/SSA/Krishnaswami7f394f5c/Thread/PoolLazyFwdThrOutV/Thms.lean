module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrOutVA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrOutVA.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdW.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrOutV

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrOutV
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt stripTok)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzBd LzSt bdPerm tkn)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn RoundPool)
open _root_.SSA.Vf0941925.SC.Pool (LzSt.ftbOut)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem fwdThr_out_skelV {Jr : Zr → Part 𝔸 W Fml → Prop}
    {start : Prop} {B : Finset 𝔸} {lb : MvLbl 𝔸 W Fml Zr}
    (H : FwdHyp M sem E own G Rs F τz d Jr)
    {θ θ' : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {pre₀ : List (𝔸 × 𝔸)}
    {D : Finset 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr} {ρ ρ' : Cfg 𝔸 S W Fml Y} {g g' : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {N : Finset 𝔸} {z : Part 𝔸 W Fml} {acc : Bool}
    {Dl : Finset 𝔸} {σl σl' : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml}
    {sl : 𝔸} {Bl Nl : Finset 𝔸} {lbl : MvLbl 𝔸 W Fml Z} {l₀l : MvLbl 𝔸 W Fml Y}
    {xp : Cfg 𝔸 S W Fml Y} {xg : Part 𝔸 W Fml}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh y (D, σr, (ρ, g, o)) (Dl, σl, Sum.inl y))

    (hatx : FwdAtW M sem E own G Rs F τz d θ pre₀ gh x (D, σr, (ρ, g, o)) (Dl, σl, Sum.inl x))
    (hbd : y = x ∨ (LzBd (Z := Z) x lbl y ∧ Bl = ∅)) (hsh : (shown y).2 = (shown x).2)
    (hpp : ∀ b ∈ pre, b ∈ pre₀) (hpvy : y.priv = x.priv)
    (hpool : bdPerm pre • y.pool = bdPerm pre₀ • x.pool)
    (hag : ∀ a ∈ D, θ' a = θ a) (hρ : ρ.pool ≠ FMap.empty)

    (hmvR : (sys M sem (Env.goOn M sem E F d)).move (D, σr, (ρ, g, o)) acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)))
    (hacc : acc = true → F o.env)

    (hFl : FitsAt sem σl (shown y) zl)
    (hll : LRel NoRes lbl l₀l) (hbsl : BStep M sem y.pool sl Bl Nl l₀l xp)
    (hmade : l₀l.made = ∅)
    (hrel : ∀ (ℓ : 𝔸) (r : Part 𝔸 W Fml), l₀l = .node (.release ℓ r) → y.pool.lk.val ℓ = none)
    (hstp : ∀ (a : 𝔸) (p : Part 𝔸 W Fml), l₀l = .node (.stop a p) → stripTok y.priv p = p)
    (hprod : BigJoin (xp.part ((Env.liberal M sem E F).part y.env)) xp.slots xg)
    (hhid : Disjoint lbl.names y.env.free) (hw : Disjoint lbl.names y.wait)
    (hNs : Nl ⊆ y.seen ∪ Bl ∪ lbl.names)
    (hMl : Move sem σl (shown y) lbl σl' (shown ((LzSt.ftbOut y) xp xg Bl lbl)))
    (hFl' : Fits sem σl' (shown ((LzSt.ftbOut y) xp xg Bl lbl)))
    (hBl : Disjoint Bl (Dl ∪ supp (𝔸 := 𝔸) zl.1))

    (hnames : ∃ s : Finset 𝔸, s ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) z.1 ∧ Supports (↑s : Set 𝔸) σr' ∧
      Supports (↑s : Set 𝔸) ((ρ', g', o) : (Env.goOn M sem E F d).Q) ∧
      ∀ a ∈ s, θ' a ∈ Dl ∪ Nl ∪ supp (𝔸 := 𝔸) zl.1)
    (hround : RoundPool τz (θ' • σr') σl')
    (hpre : ∀ b ∈ pre, b.2 ∉ Bl ∪ lbl.names)
    (hrest : BackPool (bdPerm pre) σl' ((LzSt.ftbOut y) xp xg Bl lbl) (θ' • ρ'))
    (htbl : BackTbl (bdPerm pre) ∅ σl' ((LzSt.ftbOut y) xp xg Bl lbl)
      ((θ' • ρ').withTbl (θ' • σr').toTbl))
    (hrestTbl : ρ'.toTbl = Tbl.nil) (hrestOut : ρ'.out = FMap.empty)
    (hprodR : BigJoin (ρ'.part ((Env.liberal M sem E F).part o)) ρ'.slots g')
    (htk : Disjoint (tkn xg) y.env.free)
    (hρ' : ρ'.pool ≠ FMap.empty) (hout : σr'.out = FMap.empty)
    (hFr : Fits sem σr' g')
    (hcpShare : ShClause xp y.priv ((Env.liberal M sem E F).part y.env)) :
    FwdMoveToW M sem E own G Rs F τz d θ pre₀ x start D (ρ, g, o) B N lb acc False
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', (ρ', g', o)) (Dl, σl, Sum.inl x) :=
  proof_fwdThr_out_skelV H hat hatx hbd hsh hpp hpvy hpool hag hρ hmvR hacc hFl hll hbsl hmade hrel hstp hprod hhid hw hNs hMl hFl' hBl hnames hround hpre hrest htbl hrestTbl hrestOut hprodR htk hρ' hout hFr hcpShare

end

end SSA.V7f394f5c.SC.Pool
