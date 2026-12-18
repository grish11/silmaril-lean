module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkSt.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinks.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KLinkMv

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KLinkMv
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem sdSys_move_lift {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    {acc : Bool} (h : (sys M sem L).move a acc b) (PL PT : Finset 𝔸) :
    ∃ PL' PT' : Finset 𝔸, (sdSys M sem L).move (a, PL, PT) acc (b, PL', PT') :=
  proof_sdSys_move_lift h PL PT

theorem sdSys_chain_lift {L : SSA.Pool.Env 𝔸 W Fml X}
    {P : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) → (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) → Prop}
    {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : Relation.ReflTransGen (fun u v => (sys M sem L).move u false v ∧ P u v) a b)
    (PL PT : Finset 𝔸) :
    ∃ PL' PT' : Finset 𝔸, Relation.ReflTransGen
      (fun u v => (sdSys M sem L).move u false v ∧ P u.1 v.1) (a, PL, PT) (b, PL', PT') :=
  proof_sdSys_chain_lift h PL PT

theorem sdSys_chain_reach {L : SSA.Pool.Env 𝔸 W Fml X}
    {P : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) → (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) → Prop}
    {a b : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun u v => (sdSys M sem L).move u false v ∧ P u.1 v.1) a b) :
    (sdSys M sem L).Reach a b :=
  proof_sdSys_chain_reach h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem frLinkMvOk : FrLinkMvOk sem M E own G Rs F Jr J J' sd c c' τ :=
  proof_frLinkMvOk

end

end SSA.V7f394f5c.SC.Pool
