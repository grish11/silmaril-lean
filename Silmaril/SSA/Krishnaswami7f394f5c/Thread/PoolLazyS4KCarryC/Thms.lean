module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryC.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KKeepSt.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryC

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryC
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (IsTake)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Z]

theorem cc_take_lk_none {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) {n : 𝔸} (h : σ.lk.val n = none) :
    σ₁.lk.val n = none :=
  proof_cc_take_lk_none hl hm h

theorem cc_take_th_none {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) {n : 𝔸} (h : σ.th.val n = none) :
    σ₁.th.val n = none :=
  proof_cc_take_th_none hl hm h

theorem cc_chain_lk_none {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') {n : 𝔸} (hn : σ.lk.val n = none) : σ'.lk.val n = none :=
  proof_cc_chain_lk_none h hn

theorem cc_chain_th_none {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') {n : 𝔸} (hn : σ.th.val n = none) : σ'.th.val n = none :=
  proof_cc_chain_th_none h hn

theorem cc_fit_cell {σ : Cfg 𝔸 S W Fml X} {g f gf : Part 𝔸 W Fml} (hj : Join g f gf)
    (hfit : Fits sem σ gf) {ℓ : 𝔸} (hc : ℓ ∈ g.2.2.1.dom) : σ.lk.val ℓ ≠ none :=
  proof_cc_fit_cell hj hfit hc

theorem cc_fit_hdl {σ : Cfg 𝔸 S W Fml X} {g f gf : Part 𝔸 W Fml} (hj : Join g f gf)
    (hfit : Fits sem σ gf) {a : 𝔸} (hc : a ∈ g.2.1.dom) : σ.th.val a ≠ none :=
  proof_cc_fit_hdl hj hfit hc

theorem cc_noCell_of_none {L : Cfg 𝔸 S W Fml Z} {g₀ f gf : Part 𝔸 W Fml} (hj : Join g₀ f gf)
    (hfit : Fits sem L gf) {ℓ : 𝔸} (hn : L.lk.val ℓ = none) : CCNoCell sem L g₀ ℓ :=
  proof_cc_noCell_of_none hj hfit hn

theorem cc_noHdl_of_none {L : Cfg 𝔸 S W Fml Z} {g₀ f gf : Part 𝔸 W Fml} (hj : Join g₀ f gf)
    (hfit : Fits sem L gf) {a : 𝔸} (hn : L.th.val a = none) : CCNoHdl sem L g₀ a :=
  proof_cc_noHdl_of_none hj hfit hn

theorem cc_take (θ : FinPerm 𝔸) {L : Cfg 𝔸 S W Fml Z} {g₀ : Part 𝔸 W Fml}
    {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) (σl : Cfg 𝔸 S W Fml Z)
    (hpre : RawChain sem L g₀ σl (θ • g))
    (hLk : CCLk sem θ L g₀ σ σl) (hTh : CCTh sem θ L g₀ σ σl) :
    ∃ (σl₁ : Cfg 𝔸 S W Fml Z) (l' : MvLbl 𝔸 W Fml Z), IsTake l' ∧
      Move sem σl (θ • g) l' σl₁ (θ • g₁) ∧ CCLk sem θ L g₀ σ₁ σl₁ ∧ CCTh sem θ L g₀ σ₁ σl₁ ∧
      ∀ (m : 𝔸) (R : Fml) (q : Part 𝔸 W Fml), σ₁.lk.val m = some (R, .free q) →
        σ₁.lk.val m = σ.lk.val m ∧ σl₁.lk.val (θ m) = σl.lk.val (θ m) :=
  proof_cc_take θ hl hm σl hpre hLk hTh

theorem cc_chain (θ : FinPerm 𝔸) {L : Cfg 𝔸 S W Fml Z} {g₀ : Part 𝔸 W Fml}
    {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} (h : RawChain sem σ g σ' g') :
    ∀ σl : Cfg 𝔸 S W Fml Z, RawChain sem L g₀ σl (θ • g) →
      CCLk sem θ L g₀ σ σl → CCTh sem θ L g₀ σ σl →
      ∃ σl' : Cfg 𝔸 S W Fml Z, RawChain sem σl (θ • g) σl' (θ • g') ∧
        ∀ (m : 𝔸) (R : Fml) (q : Part 𝔸 W Fml), σ'.lk.val m = some (R, .free q) →
          σ.lk.val m = some (R, .free q) ∧ σl'.lk.val (θ m) = σl.lk.val (θ m) :=
  proof_cc_chain θ h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr X' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] [Nominal 𝔸 X'] {M : Machine 𝔸 S W}
  {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E₀.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
  {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E₀.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E₀ F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E₀ G Rs F).Q}

theorem cc_start_lk (hN : S4NoExpSubOk (Y := Y) M sem own)
    (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    (hne : NoExp sem l.2.1 ((Env.liberal M sem E₀ F).part x.env) pre x)
    {σ : Cfg 𝔸 S W Fml X'} (hT : σ.toTbl = r.2.1.toTbl) {g f : Part 𝔸 W Fml}
    (hsub : Sub (θ • g) ((Env.liberal M sem E₀ F).part x.env)) (hj : Join (θ • g) f (shown x)) :
    CCLk sem θ l.2.1 (θ • g) σ l.2.1 :=
  proof_cc_start_lk hN hat hne hT hsub hj

theorem cc_start_th (hat : FwdAtW M sem E₀ own G Rs F τz d θ pre gh x r l)
    {σ : Cfg 𝔸 S W Fml X'} (hT : σ.toTbl = r.2.1.toTbl) {g f : Part 𝔸 W Fml}
    (hj : Join (θ • g) f (shown x)) :
    CCTh sem θ l.2.1 (θ • g) σ l.2.1 :=
  proof_cc_start_th hat hT hj

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

theorem s4CarryChainOk {own : W → Finset 𝔸} (hL : S4LibShownOk (Y := Y) M sem own)
    (hN : S4NoExpSubOk (Y := Y) M sem own) : S4CarryChainOk (Y := Y) M sem own :=
  proof_s4CarryChainOk hL hN

end

end SSA.V7f394f5c.SC.Pool
