module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolStageFwd.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdOutInl

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyFwdOutInl
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem fwi_move {X : Type u} {E : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {acc : Bool} (h : (sys M sem E).move a acc b) :
    b.2.1.out = a.2.1.out ∨
      ∃ t v, a.2.1.out.val t = some v ∧ b.2.1.out = a.2.1.out.erase t :=
  proof_fwi_move h

theorem fwi_move_sub {X : Type u} {E : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {acc : Bool} (h : (sys M sem E).move a acc b) {k : 𝔸} {v : X × Part 𝔸 W Fml}
    (hv : b.2.1.out.val k = some v) : a.2.1.out.val k = some v :=
  proof_fwi_move_sub h hv

theorem fwi_chain_sub {X : Type u} {E : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : Relation.ReflTransGen (fun a b => (sys M sem E).move a false b) a b) {k : 𝔸}
    {v : X × Part 𝔸 W Fml} (hv : b.2.1.out.val k = some v) : a.2.1.out.val k = some v :=
  proof_fwi_chain_sub h hv

theorem fwi_chain_keep {X : Type u} {E : SSA.Pool.Env 𝔸 W Fml (Y ⊕ X)}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ X) × E.Q}
    (h : Relation.ReflTransGen (fun a b => (sys M sem E).move a false b) a b)
    (hk : KeepsInr a.2.1 b.2.1) :
    Relation.ReflTransGen
      (fun a b => (sys M sem E).move a false b ∧ KeepsInr a.2.1 b.2.1) a b :=
  proof_fwi_chain_keep h hk

theorem fwdContInlOk (τ : A → A') (d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y) :
    FwdContInlOk M sem τ d :=
  proof_fwdContInlOk τ d

end

end SSA.V76b54c82.SC.Pool
