module

public import Silmaril.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChAcq.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryA
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V79f482db.SC.Pool (IsTake TakeChain)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem take_free_kept {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) {ℓ : 𝔸} {R : Fml}
    {q : Part 𝔸 W Fml} (h : σ₁.lk.val ℓ = some (R, .free q)) : σ₁.lk.val ℓ = σ.lk.val ℓ :=
  proof_take_free_kept hl hm h

theorem takeChain_free_kept {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {PL PT PL' PT' : Finset 𝔸} (h : TakeChain sem σ g PL PT σ' g' PL' PT') (ℓ : 𝔸) (R : Fml)
    (q : Part 𝔸 W Fml) (hfree : σ'.lk.val ℓ = some (R, .free q)) :
    σ.lk.val ℓ = σ'.lk.val ℓ ∧ (ℓ ∈ PL → ℓ ∈ PL') :=
  proof_takeChain_free_kept h ℓ R q hfree

theorem s4TakeSideOk : S4TakeSideOk (𝔸 := 𝔸) (W := W) S sem :=
  proof_s4TakeSideOk

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

theorem s4OwnBackOk {own : W → Finset 𝔸} : S4OwnBackOk (Y := Y) M sem own :=
  proof_s4OwnBackOk

end

end SSA.V7f394f5c.SC.Pool
