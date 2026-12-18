module

public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4Inv.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4K

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4K
   Edition 7f394f5c. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (RdL S4K)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem s4KeepOk_of {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
    (h1 : S4FirstOk M sem E own G Rs F Jr J J' sd c c' τ) (h2 : S4StepOk M sem E own G Rs F Jr J J' sd c c' τ)
    (h3 : S4MoveOk M sem E own G Rs F Jr J J' sd c c' τ) : S4KeepOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4KeepOk_of h1 h2 h3

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem s4Dk_of (h2 : S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ) (h3 : S4DkI3Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h5 : S4DkI5Ok M sem E own G Rs F Jr J J' sd c c' τ) (h6 : S4DkI6Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h4 : S4DkI4Ok M sem E own G Rs F Jr J J' sd c c' τ) (hp : S4DkPrivOk M sem E own G Rs F Jr J J' sd c c' τ) (hk : S4DkPreOk M sem E own G Rs F Jr J J' sd c c' τ)
    {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)}
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hc : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l') (hcut : S4Cut M sem E G F Jr c τ u' Ls') :
    S4Dk M sem E G Rs F Jr c c' τ t Ls' θ' pre' x' r' l' :=
  proof_s4Dk_of h2 h3 h5 h6 h4 hp hk hc hcut

theorem s4At_of (hcu : S4CutOk M sem E own G Rs F Jr J J' sd c c' τ) (h2 : S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ) (h3 : S4DkI3Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h5 : S4DkI5Ok M sem E own G Rs F Jr J J' sd c c' τ) (h6 : S4DkI6Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h4 : S4DkI4Ok M sem E own G Rs F Jr J J' sd c c' τ) (hp : S4DkPrivOk M sem E own G Rs F Jr J J' sd c c' τ) (hk : S4DkPreOk M sem E own G Rs F Jr J J' sd c c' τ)
    {kd : S4K 𝔸} {t : 𝔸} {ot : Option Fml} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls Ls' : List (RdL M sem E G F c τ Jr)}
    {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {θ' : FinPerm 𝔸} {pre' : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸}
    {x' : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Env.goOn M sem E F (Tree.go c)).Q}
    {l' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hc : S4Ctx M sem E own G Rs F Jr J J' sd c c' τ kd t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l') :
    S4At M sem E own G Rs F Jr J c c' τ sd t ot u' Ls' θ' pre' x' r' l' :=
  proof_s4At_of hcu h2 h3 h5 h6 h4 hp hk hc

theorem s4FirstOk_of (hf : S4FirstFrOk M sem E own G Rs F Jr J J' sd c c' τ) (hd : S4FirstDkOk M sem E own G Rs F Jr J J' sd c c' τ)
    (hcf : S4FirstCutOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4FirstOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4FirstOk_of hf hd hcf

theorem s4StepOk_of (hc : S4StepCopyOk M sem E own G Rs F Jr J J' sd c c' τ) (hf : S4StepFrOk M sem E own G Rs F Jr J J' sd c c' τ)
    (hcu : S4CutOk M sem E own G Rs F Jr J J' sd c c' τ) (h2 : S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ) (h3 : S4DkI3Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h5 : S4DkI5Ok M sem E own G Rs F Jr J J' sd c c' τ) (h6 : S4DkI6Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h4 : S4DkI4Ok M sem E own G Rs F Jr J J' sd c c' τ) (hp : S4DkPrivOk M sem E own G Rs F Jr J J' sd c c' τ) (hk : S4DkPreOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4StepOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4StepOk_of hc hf hcu h2 h3 h5 h6 h4 hp hk

theorem s4MoveOk_of (hh : S4MoveHypOk M sem E own G Rs F Jr J J' sd c c' τ) (hb : S4BegsFrOk M sem E own G Rs F Jr J J' sd c c' τ)
    (hf : S4MoveFrOk M sem E own G Rs F Jr J J' sd c c' τ) (hcu : S4CutOk M sem E own G Rs F Jr J J' sd c c' τ)
    (h2 : S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ) (h3 : S4DkI3Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h5 : S4DkI5Ok M sem E own G Rs F Jr J J' sd c c' τ) (h6 : S4DkI6Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h4 : S4DkI4Ok M sem E own G Rs F Jr J J' sd c c' τ) (hp : S4DkPrivOk M sem E own G Rs F Jr J J' sd c c' τ) (hk : S4DkPreOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4MoveOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4MoveOk_of hh hb hf hcu h2 h3 h5 h6 h4 hp hk

theorem s4KeepOk_of_tree (f1 : S4FirstFrOk M sem E own G Rs F Jr J J' sd c c' τ) (f2 : S4FirstDkOk M sem E own G Rs F Jr J J' sd c c' τ)
    (f3 : S4FirstCutOk M sem E own G Rs F Jr J J' sd c c' τ)
    (sc : S4StepCopyOk M sem E own G Rs F Jr J J' sd c c' τ) (sf : S4StepFrOk M sem E own G Rs F Jr J J' sd c c' τ)
    (mh : S4MoveHypOk M sem E own G Rs F Jr J J' sd c c' τ) (mb : S4BegsFrOk M sem E own G Rs F Jr J J' sd c c' τ) (mf : S4MoveFrOk M sem E own G Rs F Jr J J' sd c c' τ)
    (hcu : S4CutOk M sem E own G Rs F Jr J J' sd c c' τ)
    (h2 : S4DkI2Ok M sem E own G Rs F Jr J J' sd c c' τ) (h3 : S4DkI3Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h5 : S4DkI5Ok M sem E own G Rs F Jr J J' sd c c' τ) (h6 : S4DkI6Ok M sem E own G Rs F Jr J J' sd c c' τ)
    (h4 : S4DkI4Ok M sem E own G Rs F Jr J J' sd c c' τ) (hp : S4DkPrivOk M sem E own G Rs F Jr J J' sd c c' τ) (hk : S4DkPreOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4KeepOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4KeepOk_of_tree f1 f2 f3 sc sf mh mb mf hcu h2 h3 h5 h6 h4 hp hk

end

end SSA.V7f394f5c.SC.Pool
