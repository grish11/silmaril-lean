module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrBaseA.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdThrOutVA

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdThrOutVA
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem fov_take {σ σ' : Cfg 𝔸 S W Fml X} {g g' g₀ z₀ : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (hgv : l.given.Nonempty) (hnc : ∀ t x p o, l ≠ .cont t x p o)
    (hm : Move sem σ g l σ' g') (h2 : g₀.2 = g.2) (hF : FitsAt sem σ g₀ z₀) :
    ∃ gm : Part 𝔸 W Fml, Move sem σ g₀ l σ' gm ∧ gm.2 = g'.2 ∧ MvOk sem g₀ l gm ∧
      Fits sem σ' gm :=
  proof_fov_take hgv hnc hm h2 hF

theorem LzBd.fov_given {Q : Type u} [MulAction (FinPerm 𝔸) Q] {x y : LzSt 𝔸 S W Fml Y Q}
    {l : MvLbl 𝔸 W Fml Z} (h : LzBd x l y) : l.given.Nonempty :=
  LzBd.proof_fov_given h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}

theorem FwdAtW.mono_names {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {q : (Env.lazyOf M sem E G Rs F).Q}
    (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r (D, σ, q)) (hD : D ⊆ D')
    (hρ : r.2.2.1.pool ≠ FMap.empty) :
    FwdAtW M sem E own G Rs F τz d θ pre gh x r (D', σ, q) :=
  FwdAtW.proof_mono_names h hD hρ

end

end SSA.V76b54c82.SC.Pool
