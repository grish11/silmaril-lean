module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareD.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcqA.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrBase.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrFork.Thms
public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrAcqA.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcqA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrAcqA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V6807f849.SC.Pool (CellFree)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fta_slots {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) :
    ∀ i ∈ x.pool.slots, ∃ (q₁ q₂ : Part 𝔸 W Fml) (j : Slot 𝔸),
      Join q₁ q₂ (x.pool.part ((Env.liberal M sem E F).part x.env) i) ∧ (q₂ = emp ∨ q₂ = x.park) ∧
      j ∈ (θ • σr).slots ∧ Sub (bdPerm pre • q₁) ((θ • σr).part (θ • ga) j) ∧
      (∀ k, j = .lock k → i = .lock k ∧ ∃ R r', x.pool.lk.val k = some (R, .free r')) :=
  proof_fta_slots hat hρ

theorem fta_fix_own {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) {n : 𝔸} (hn : n ∈ x.pool.lk.dom ∪ x.pool.th.dom) :
    bdPerm pre n = n :=
  proof_fta_fix_own hat hρ hn

theorem fta_cellFree_prod {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D : Finset 𝔸} {σr : Cfg 𝔸 S W Fml Zr} {ρ : Cfg 𝔸 S W Fml Y} {ga zr : Part 𝔸 W Fml}
    {o : LibSt 𝔸 S W Fml Y E.Q} {Dl : Finset 𝔸} {σl : Cfg 𝔸 S W Fml Z}
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σr, (ρ, ga, o)) (Dl, σl, Sum.inl x))
    (hρ : ρ.pool ≠ FMap.empty) (hz : FitsAt sem σr ga zr) {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    (hl : σr.lk.val ℓ = some (R, .free r)) (hn : bdPerm pre (θ ℓ) = θ ℓ)
    (hpk : θ ℓ ∉ x.park.2.2.1.dom) :
    CellFree (θ ℓ) x.prod :=
  proof_fta_cellFree_prod hsem hat hρ hz hl hn hpk

end

end SSA.V76b54c82.SC.Pool
