module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarry.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KChAcq.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KCarryN

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KCarryN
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
open _root_.SSA.Vcf4d4394.SC.Pool (RawChain slotOwn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve2a996fe.SC.Pool.LzSt (shown)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem s4ns_lift_step {σ σ₁ : Cfg 𝔸 S W Fml X} {g g₁ f g₀ f' gf : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (hl : IsTake l) (hm : Move sem σ g l σ₁ g₁) (hj : Join g f g₀)
    (hj' : Join g₀ f' gf) (hfit : Fits sem (s4caBare σ) gf) :
    ∃ g₀₁ gf₁ : Part 𝔸 W Fml, Join g₁ f g₀₁ ∧ Join g₀₁ f' gf₁ ∧
      Move sem σ g₀ l σ₁ g₀₁ ∧ Fits sem (s4caBare σ₁) gf₁ :=
  proof_s4ns_lift_step hl hm hj hj' hfit

theorem s4ns_lift {σ σ' : Cfg 𝔸 S W Fml X} {g g' f g₀ f' gf : Part 𝔸 W Fml}
    (h : RawChain sem σ g σ' g') (hj : Join g f g₀) (hj' : Join g₀ f' gf)
    (hfit : Fits sem (s4caBare σ) gf) :
    ∃ g₀' : Part 𝔸 W Fml, Join g' f g₀' ∧ RawChain sem σ g₀ σ' g₀' :=
  proof_s4ns_lift h hj hj' hfit

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem s4ns_bare_fit {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAtW M sem E own G Rs F τz d θ pre gh x r l)
    (hL : Sub ((Env.liberal M sem E F).part x.env) (shown x)) {g₀ : Part 𝔸 W Fml}
    (hBJ : BigJoin (l.2.1.part ((Env.liberal M sem E F).part x.env))
      (l.2.1.slots.filter fun i => slotOwn i) g₀) :
    ∃ f gf : Part 𝔸 W Fml, Join g₀ f gf ∧ Fits sem (s4caBare l.2.1) gf :=
  proof_s4ns_bare_fit hat hL hBJ

theorem s4NoExpSubOk {own : W → Finset 𝔸} (hL : S4LibShownOk (Y := Y) M sem own) :
    S4NoExpSubOk (Y := Y) M sem own :=
  proof_s4NoExpSubOk hL

end

end SSA.V7f394f5c.SC.Pool
