module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdFlush.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcq.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcqC

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrAcqC
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fta2_prodAt_acq {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z p p' : Part 𝔸 W Fml} {ℓ : 𝔸}
    {r : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml} {i : Slot 𝔸}
    (h : TAct sem σ.toTbl p (.acquire ℓ r) T' p')
    (hz : BigJoin (σ.part g) σ.slots z) (hi : i ∈ σ.slots)
    (hil : ∀ ℓ, i ≠ .lock ℓ) (hp : σ.part g i = p)
    (hacq : ∀ cz, z.2.2.1.val ℓ = some cz → cz.held = false) :
    ∃ cz, z.2.2.1.val ℓ = some cz ∧
      BigJoin (Function.update ((σ.withTbl T').part g) i p') (σ.withTbl T').slots
        ((z.1, z.2.1, z.2.2.1.insert ℓ (cz.setHeld true), z.2.2.2) : Part 𝔸 W Fml) :=
  proof_fta2_prodAt_acq h hz hi hil hp hacq

theorem fta2_shown_copy {Q₀ : Type u} {x x' : LzSt 𝔸 S W Fml Y Q₀} {n : 𝔸} {R R' : Fml}
    {r' : Part 𝔸 W Fml} {cz : LCell Fml}
    (hlk : x'.pool.lk = x.pool.lk.insert n (R, .held)) (hpriv : x'.priv = x.priv)
    (hn : n ∉ x.priv) (hfree : x.pool.lk.val n = some (R', .free r'))
    (hcz : x.prod.2.2.1.val n = some cz)
    (hprod : x'.prod = (x.prod.1, x.prod.2.1, x.prod.2.2.1.insert n (cz.setHeld true),
      x.prod.2.2.2)) :
    (shown x') = (shown x) :=
  proof_fta2_shown_copy hlk hpriv hn hfree hcz hprod

theorem ftaCopyOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q]
    (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
    FtaCopyOk M sem E own G Rs F τz d Jr :=
  proof_ftaCopyOk E own G Rs F τz d Jr

end

end SSA.V76b54c82.SC.Pool
