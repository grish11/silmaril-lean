module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Thms
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4KPre

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KPre
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V76b54c82.SC.Pool (PreLink)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem sysStep_known_sub {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : (sys M sem L).step a b) : a.1 ⊆ b.1 :=
  proof_sysStep_known_sub h

theorem sysMove_known_sub {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    {acc : Bool} (h : (sys M sem L).move a acc b) : a.1 ⊆ b.1 :=
  proof_sysMove_known_sub h

theorem sysMoves_known_sub {L : SSA.Pool.Env 𝔸 W Fml X} {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q}
    (h : Relation.ReflTransGen (fun a b => (sys M sem L).move a false b) a b) : a.1 ⊆ b.1 :=
  proof_sysMoves_known_sub h

theorem stTrK_preLink {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {θ θ' : FinPerm 𝔸} {pre pre' : List (𝔸 × 𝔸)}
    {x x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {start : Prop} {Dr Dl : Finset 𝔸}
    {q q' : (Env.goOn M sem E F d).Q} {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml X} {acc : Bool}
    {ek : Prop} (h : MvRec M sem E F d θ pre x θ' pre' x' start Dr Dl q q' B N lb acc ek) :
    PreLink θ pre pre' start Dr Dl :=
  proof_stTrK_preLink h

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

theorem s4DkPreOk : S4DkPreOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4DkPreOk

end

end SSA.V7f394f5c.SC.Pool
