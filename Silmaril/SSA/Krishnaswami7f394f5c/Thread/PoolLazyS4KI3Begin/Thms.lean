module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KContGive.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KI3Begin

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KI3Begin
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V76b54c82.SC.Pool (RdL)
open _root_.SSA.V96c4f21a.SC.Pool (NotGiven)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem i3b_supp_inr {X Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Z] (y : Z) :
    supp (𝔸 := 𝔸) (Sum.inr y : X ⊕ Z) = supp y :=
  proof_i3b_supp_inr y

theorem i3b_given (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸}
    {ot : Option Fml} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    (hFr : S4Fr M sem E own G F Jr J c τ sd t ot u Ls r) {p : RdL M sem E G F c τ Jr}
    (hpL : p ∈ Ls) {x' : A} {rp : Part 𝔸 W Fml}
    (hret : p.1.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), rp)) {n : 𝔸}
    (hN : NotGiven M sem G F c c' τ Jr t p.1 p.2 n) :
    n ∉ (MvLbl.cont t (Sum.inr (τ x') : Y ⊕ A') rp (p.1.2.2.1.tok.val t) :
      MvLbl 𝔸 W Fml (Y ⊕ A')).given :=
  proof_i3b_given H hFr hpL hret hN

theorem i3BeginOk : I3BeginOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_i3BeginOk

end

end SSA.V7f394f5c.SC.Pool
