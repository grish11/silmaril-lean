module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDetachA.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDetachB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrDetachB
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {own : W → Finset 𝔸} {G : Finset 𝔸} {E : SSA.Pool.Env 𝔸 W Fml Y}
    [MulAction (FinPerm 𝔸) E.Q] {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
    {Jr : Zr → Part 𝔸 W Fml → Prop} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr}
    {ρ : Cfg 𝔸 S W Fml Y} {ga ga' : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} {z : Part 𝔸 W Fml}
    {acc : Bool} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z} {zl : Part 𝔸 W Fml} {s a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p p' : Part 𝔸 W Fml} {Q : Fml} {e : ThrE (Part 𝔸 W Fml)} {μ : FinPerm 𝔸}

theorem ftd_na (C : FtdCtx M sem E own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl σl zl
      s a κ p p' Q e μ) :
    ∀ (k : S.Kind) (v : S.Arg k)
      (κ' : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p₁ : Part 𝔸 W Fml),
      x.pool.pool.val (μ s) ≠ some (Tree.node ⟨.inl k, v⟩ κ', p₁) :=
  proof_ftd_na C

theorem ftd_pool_after (C : FtdCtx M sem E own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ) {T : Tbl 𝔸 W Fml} :
    (θ • ρ.setThr s (κ PUnit.unit) p').pool =
      (bdPerm pre • (x.pool.withTbl T).setThr (μ s) ((fun r => μ • κ (μ⁻¹ • r)) PUnit.unit)
        (μ • p')).pool :=
  proof_ftd_pool_after C

theorem ftd_real_th_ne (C : FtdCtx M sem E own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ) (n : 𝔸) (hn : n ≠ μ a) :
    (θ • (σr.toTbl.thDel a)).th.val n = (θ • σr.toTbl).th.val n :=
  proof_ftd_real_th_ne C n hn

theorem ftd_real_th_self (C : FtdCtx M sem E own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc
      Dl σl zl s a κ p p' Q e μ) :
    (θ • (σr.toTbl.thDel a)).th.val (μ a) = none :=
  proof_ftd_real_th_self C

theorem ftd_own_gone (C : FtdCtx M sem E own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ) {T : Tbl 𝔸 W Fml} (hT : T.th = x.pool.th.erase (μ a)) :
    μ a ∉ (bdPerm pre • T).th.dom :=
  proof_ftd_own_gone C hT

theorem ftd_own_priv (C : FtdCtx M sem E own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ)
    {start : Prop}
    (hxth : x.pool.th.val (μ a) = some (μ • (Q, e))) (hP : μ a ∈ x.priv) :
    FwdMoveTo M sem E own G Rs F τz d θ pre x start D (ρ, ga, o) ∅ ∅ (.node (.detach a)) acc False
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.thDel a),
        (ρ.setThr s (κ PUnit.unit) p', ga', o)) (Dl, σl, Sum.inl x) :=
  proof_ftd_own_priv C hxth hP

theorem ftd_own_copy (C : FtdCtx M sem E own G Rs F τz d Jr θ pre gh x D σr ρ ga ga' o z acc Dl
      σl zl s a κ p p' Q e μ)
    {start : Prop}
    (hxth : x.pool.th.val (μ a) = some (μ • (Q, e))) (hP : μ a ∉ x.priv)
    (hσl : μ a ∈ σl.th.dom) :
    FwdMoveTo M sem E own G Rs F τz d θ pre x start D (ρ, ga, o) ∅ ∅ (.node (.detach a)) acc False
      (D ∪ ∅ ∪ supp (𝔸 := 𝔸) z.1, σr.withTbl (σr.toTbl.thDel a),
        (ρ.setThr s (κ PUnit.unit) p', ga', o)) (Dl, σl, Sum.inl x) :=
  proof_ftd_own_copy C hxth hP hσl

end

end SSA.V7f394f5c.SC.Pool
