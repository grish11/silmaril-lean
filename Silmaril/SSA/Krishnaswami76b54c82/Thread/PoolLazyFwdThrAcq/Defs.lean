module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrAcqA.Defs

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrAcq
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

def FtaCopyOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtaCaseOk M sem E own G Rs F τz d Jr fun θ _ x ℓ _ =>
    θ ℓ ∉ x.priv ∧ ∃ R r', x.pool.lk.val (θ ℓ) = some (R, .free r')

def FtaOutOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtaCaseOk M sem E own G Rs F τz d Jr fun θ pre x ℓ r =>
    θ ℓ ∉ x.priv ∧ (∀ R r', x.pool.lk.val (θ ℓ) ≠ some (R, .free r')) ∧
      Disjoint (supp (𝔸 := 𝔸) (θ • r)) (pre.map Prod.snd).toFinset

def FtaBindOk (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) : Prop :=
  FtaCaseOk M sem E own G Rs F τz d Jr fun θ pre x ℓ r =>
    θ ℓ ∉ x.priv ∧ (∀ R r', x.pool.lk.val (θ ℓ) ≠ some (R, .free r')) ∧
      ¬ Disjoint (supp (𝔸 := 𝔸) (θ • r)) (pre.map Prod.snd).toFinset

end

end SSA.V76b54c82.SC.Pool
