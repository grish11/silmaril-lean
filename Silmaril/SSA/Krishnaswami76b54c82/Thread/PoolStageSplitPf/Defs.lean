module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolStageSplitPf
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V76b54c82.Sys3

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Sys3

section

variable {St : Type*}

def into (W : Sys3 St) (P : St → Prop) : Sys3 St where
  a s s' := W.a s s' ∧ P s'
  b s s' := W.b s s' ∧ P s'
  m s acc s' := W.m s acc s' ∧ P s'
  bot₁ := W.bot₁
  bot₂ := W.bot₂

end

end SSA.V76b54c82.Sys3

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {Z : Type u} [Nominal 𝔸 Z] {E : SSA.Pool.Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

def Stay3 (t : 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)) : Prop :=
  t ∈ v.2.1.pool.dom ∨ t ∈ v.2.1.out.dom ∨ t ∈ v.2.2.1.pool.dom

def Gone3 (t : 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)) : Prop :=
  t ∈ v.1 ∧ v.2.1.pool.val t = none ∧ v.2.1.out.val t = none ∧ v.2.2.1.pool.val t = none

end

end SSA.V76b54c82.SC.Pool
