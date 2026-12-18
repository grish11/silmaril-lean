module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGiven.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGivenR.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KGivenR

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KGivenR
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.V79f482db.SC.Pool (StepDark sdDark)
open _root_.SSA.Vc314fd3e.SC.Pool (sdSys)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {L : SSA.Pool.Env 𝔸 W Fml X}

theorem sdDark_move_of (n : 𝔸)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸} {acc : Bool}
    (h : (sdSys M sem L).move v acc v') : (sdDark M sem L n).move v acc v' :=
  proof_sdDark_move_of n h

theorem sdDark_step_of (n : 𝔸)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdSys M sem L).step v v') (hd : StepDark n v v') : (sdDark M sem L n).step v v' :=
  proof_sdDark_step_of n h hd

theorem sdDark_reach_of_moves (n : 𝔸) (acc : Bool)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen (fun a b => (sdSys M sem L).move a acc b) v v') :
    (sdDark M sem L n).Reach v v' :=
  proof_sdDark_reach_of_moves n acc h

theorem sdDark_reach_of_answer (n : 𝔸)
    {v s v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸} {acc : Bool}
    (h₁ : (sdSys M sem L).move v acc s)
    (h₂ : Relation.ReflTransGen (fun a b => (sdSys M sem L).move a false b) s v') :
    (sdDark M sem L n).Reach v v' :=
  proof_sdDark_reach_of_answer n h₁ h₂

theorem sdDark_reach_of_sd (n : 𝔸)
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : Relation.ReflTransGen
      (fun a b => ((sdSys M sem L).step a b ∧ StepDark n a b) ∨ ∃ acc, (sdSys M sem L).move a acc b)
      v v') :
    (sdDark M sem L n).Reach v v' :=
  proof_sdDark_reach_of_sd n h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem s4GivenReachOk {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'} :
    S4GivenReachOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4GivenReachOk

theorem s4GivenOk_of_reach {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (h : S4GivenReachOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4GivenOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4GivenOk_of_reach h

end

end SSA.V7f394f5c.SC.Pool
