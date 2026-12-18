module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KDebts.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KNoStop.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KRdOpq

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KRdOpq
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E₀ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₀.Q]
  {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q → Prop} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E₀.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E₀.Q)}

theorem frel_out_none (h : FRelOf sem E₀ I d u v) (a : 𝔸) : v.2.1.out.val a = none :=
  proof_frel_out_none h a

theorem frel_rest_out (h : FRelOf sem E₀ I d u v) : v.2.2.1.out.dom = u.2.1.out.dom :=
  proof_frel_rest_out h

theorem rd_rt_dom {a b c : Part 𝔸 W Fml} (h : Join a b c) : a.2.2.2.dom ⊆ c.2.2.2.dom :=
  proof_rd_rt_dom h

theorem frel_rdOpq
    (hK : Known E₀ u.1 u.2.1 u.2.2) (h : FRelOf sem E₀ I d u v) :
    v.2.2.1.toTbl = Tbl.nil ∧
    BigJoin (v.2.2.1.part (E₀.part v.2.2.2.2)) v.2.2.1.slots v.2.2.2.1 ∧
    Disjoint v.2.2.1.pool.dom v.2.2.1.out.dom ∧
    v.2.2.2.1.2.2.2.dom ⊆ v.1 ∧
    ∀ a ∈ v.2.1.out.dom, v.2.2.1.tok.val a = none :=
  proof_frel_rdOpq hK h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem s4RdOpqOk : S4RdOpqOk sem M E own G F Jr J sd c τ :=
  proof_s4RdOpqOk

theorem s4RestOutOk : S4RestOutOk sem M E own G F Jr J sd c τ :=
  proof_s4RestOutOk

theorem s4RdJrOk : S4RdJrOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_s4RdJrOk

end

end SSA.V7f394f5c.SC.Pool
