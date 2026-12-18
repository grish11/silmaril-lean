module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdShareD.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrBase.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDesA.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrFork.Thms
public import Silmaril.SSA.KrishnaswamiForwardThreads.Thread.PoolLazyFwdThrDesA.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwdThrDesA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrDesA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem CpReason.mono_on {lk lk' : FMap 𝔸 (Fml × LockE (Part 𝔸 W Fml))} {P P' D D' : Finset 𝔸}
    {T : 𝔸 → Prop} {ℓ : 𝔸} (h : CpReason lk P D ℓ) (hT : T ℓ)
    (hfr : ∀ (a : 𝔸) (R : Fml) (p : Part 𝔸 W Fml), T a → lk.val a = some (R, .free p) → a ∉ P →
      (∃ R' : Fml, lk'.val a = some (R', .free p) ∧ a ∉ P') ∧ ∀ b ∈ p.2.2.1.dom, T b)
    (hD : D ⊆ D') : CpReason lk' P' D' ℓ :=
  CpReason.proof_mono_on h hT hfr hD

theorem fty_priv (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtyCaseOk M sem E own G Rs F τz d Jr (fun θ _ x ℓ _ => θ ℓ ∈ x.priv) :=
  proof_fty_priv E own G Rs F τz d Jr

theorem fty_copy (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtyCaseOk M sem E own G Rs F τz d Jr
      (fun θ _ x ℓ _ => θ ℓ ∉ x.priv ∧ ∃ e, x.pool.lk.val (θ ℓ) = some e ∧ e.2.isHeld = false) :=
  proof_fty_copy E own G Rs F τz d Jr

end

end SSA.V7f394f5c.SC.Pool
