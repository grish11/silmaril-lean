module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackLem
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (BackPool LzSt bdPerm supp_fst_subset_part)
open _root_.SSA.V35c1ddb8.SC.Pool (BackTbl Proph)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Ve2a996fe.SC.Pool (BackInv)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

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

theorem LzBack.proof_heap_inl (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {gL gE : Part 𝔸 W Fml} (hI : BackInv sem own G gh D σ x gL gE)
    (hP : Proph pre x) (h z : W)
    (hj : Join h (shown x).1 z) : ∃ z', Join h (bdPerm pre • x.prod.1) z' := by
  have e : (shown x).1 = x.prod.1 := rfl
  rw [e] at hj
  refine hV h x.prod.1 z (bdPerm pre) hj fun a ha => hP.fix ?_ ?_
  · exact supp_fst_subset_part hI.seenProd (hown _ ha)
  · exact Finset.disjoint_left.1 hI.noOwn ha

theorem LzBack.proof_intro_inl (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)}
    (hbs : bs = pre ++ x.bound) (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σ x σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ')
    (hLib : BackLib dz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((Env.liberal M sem E F).part x.env)
      (E.part x.env.env))
    (hD' : D' ⊆ D ∪ (bs.map Prod.snd).toFinset)
    (hFits : Fits sem σ' ((Env.liberal M sem E F).part x')) :
    LzBack M sem E F dz own G bs gh D σ (shown x) x D' σ' x' :=
  ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv, fun h z hj => LzBack.proof_heap_inl hV hown hInv hP h z hj, hD',
    hFits⟩

end

end SSA.V76b54c82.SC.Pool
