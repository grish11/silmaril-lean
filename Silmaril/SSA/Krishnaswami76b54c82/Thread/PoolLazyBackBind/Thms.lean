module

public import Silmaril.SSA.Krishnaswami.EEC.Sem.Thms
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBackBind.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyBackBind

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyBackBind
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzBd LzSt)
open _root_.SSA.V35c1ddb8.SC.Pool (PrAt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {dz : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

theorem LzBack.bind_one
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {w u : 𝔸}
    (hB : LzBack M sem E F dz own G bs gh D σ g x D' σ' x')
    (hw : w ∈ x.wait) (hu : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) x ∧ u ∉ s₀) (huD : u ∈ D)
    (hpr : PrAt bs (x.bind w u)) :
    LzBack M sem E F dz own G bs gh D σ g (x.bind w u) D' σ' x' :=
  LzBack.proof_bind_one hownE hB hw hu huD hpr

theorem LzBack.bind
    (hownE : ∀ (π : FinPerm 𝔸) (h : W), own (π • h) = (own h).map π.toEmbedding)
    {gh : BkGh 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x y₀ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E F dz own G bs gh D σ g x D' σ' x')
    (hbd : LzBd x l y₀) (hgiven : l.given ⊆ D) (hpr : PrAt bs y₀) :
    LzBack M sem E F dz own G bs gh D σ g y₀ D' σ' x' :=
  LzBack.proof_bind hownE hB hbd hgiven hpr

end

end SSA.V76b54c82.SC.Pool
