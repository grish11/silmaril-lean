module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRet.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KRetB

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRetB
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {X : Type u} [Nominal 𝔸 X] {sem : Fml → Set (Part 𝔸 W Fml)}

theorem fitsAt_unret {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret x, p)) (ho : σ.out.val t = none)
    (hF : FitsAt sem ((σ.dropThr t).putOut t x p) g z) : FitsAt sem σ g z :=
  proof_fitsAt_unret ht ho hF

theorem fitsAt_doret {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret x, p)) (hF : FitsAt sem σ g z) :
    FitsAt sem ((σ.dropThr t).putOut t x p) g z :=
  proof_fitsAt_doret ht hF

theorem move_unret {σ σ₁ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} {t : 𝔸}
    {x : X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret x, p))
    (ho : σ.out.val t = none) (h : Move sem ((σ.dropThr t).putOut t x p) g l σ₁ g')
    (hout : σ₁.out.val t = some (x, p)) :
    ∃ σ', Move sem σ g l σ' g' ∧ σ'.pool.val t = some (Tree.ret x, p) ∧
      σ'.out.val t = none ∧ σ₁ = (σ'.dropThr t).putOut t x p :=
  proof_move_unret ht ho h hout

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

theorem retMoveOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (X : Type u)
    [Nominal 𝔸 X] : RetMoveOk M sem X :=
  proof_retMoveOk M sem X

end

end SSA.V76b54c82.SC.Pool
