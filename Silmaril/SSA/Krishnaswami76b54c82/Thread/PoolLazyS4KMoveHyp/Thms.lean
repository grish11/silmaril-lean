module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMoveHyp.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMoveHypA.Thms
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4KMoveHyp

/- Neel Krishnaswami · SSA-v2 · SC/Thread/PoolLazyS4KMoveHyp
   Edition 76b54c82. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V76b54c82.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt bdPerm)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V79f482db.SC.Pool (CopyKept)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y A A' : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] {M : Machine 𝔸 S W}

theorem mh_held_of_smul (π : FinPerm 𝔸) (e : Fml × LockE (Part 𝔸 W Fml))
    (h : (π • e).2.isHeld = true) : e.2.isHeld = true :=
  proof_mh_held_of_smul π e h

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

theorem mh_given_core (g1 : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)} {q : (Env.goOn M sem E F (Tree.go c)).Q}
    {g' : Part 𝔸 W Fml}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    {lab : SSA.Pool.Lbl 𝔸 W Fml}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l)
    (hMv : Move sem σr q.2.1 (.node lab) σr' g') (hfit' : Fits sem σr' g')
    (hownL : ∀ (n : 𝔸) (r : Part 𝔸 W Fml), (lab = .acquire n r ∨ lab = .destroy n r) →
      ∀ ℓ₀ ∈ x.pool.lk.dom, bdPerm pre ℓ₀ = θ n →
      (∀ e₀, x.pool.lk.val ℓ₀ = some e₀ → e₀.2.isHeld = false) → False)
    (hownT : ∀ (a : 𝔸) (pq : Part 𝔸 W Fml), lab = .join a pq →
      ∀ (a₀ : 𝔸) (Q' : Fml) (p₀ : Part 𝔸 W Fml), x.pool.th.val a₀ = some (Q', .stopped p₀) →
      bdPerm pre a₀ = θ a → False) :
    Disjoint (θ • (MvLbl.node lab : MvLbl 𝔸 W Fml (Y ⊕ A))).given x.env.free :=
  proof_mh_given_core g1 H hat hI hMv hfit' hownL hownT

theorem mh_env (g1 : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)} {q q' : (Env.goOn M sem E F (Tree.go c)).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml (Y ⊕ A)}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l)
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hfit' : Fits sem σr' q'.2.1)
    {l₀ : MvLbl 𝔸 W Fml Y} (hl : LRel NoRes lb l₀)
    (hbs : BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q') :
    CopyKept θ pre x σr σr' ∧ Disjoint (θ • lb).given x.env.free :=
  proof_mh_env g1 H hat hI hMv hfit' hl hbs

theorem mh_thr (g1 : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (g2 : S4ContGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr σr' : Cfg 𝔸 S W Fml (Y ⊕ A)} {q q' : (Env.goOn M sem E F (Tree.go c)).Q}
    {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml (Y ⊕ A)} {z : Part 𝔸 W Fml}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l)
    (hF : FitsAt sem σr q.2.1 z) (hmv : (Env.goOn M sem E F (Tree.go c)).move q B N lb acc q')
    (hMv : Move sem σr q.2.1 lb σr' q'.2.1) (hfit' : Fits sem σr' q'.2.1)
    (lz : MvLbl 𝔸 W Fml (Y ⊕ A'))
    (hrs : RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N lb q')
    (htk : TakesOut pre x (θ • lb))
    (hlz : LRel (fun (z : Y ⊕ A) (z' : Y ⊕ A') => z' = Sum.map id τ z) (θ • lb) lz) :
    Disjoint lz.given x.env.free :=
  proof_mh_thr g1 g2 H hat hI hF hmv hMv hfit' lz hrs htk hlz

theorem mh_stop (g3 : S4LoopNoStopOk M sem E own G Rs F Jr J J' sd c c' τ)
    (H : S4Hyp M sem E own G Rs F Jr J J' sd c c' τ) {t : 𝔸} {ot : Option Fml}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × LibSt 𝔸 S W Fml Y E.Q}
    {Ls : List (RdL M sem E G F c τ Jr)} {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D : Finset 𝔸}
    {σr : Cfg 𝔸 S W Fml (Y ⊕ A)} {q q' : (Env.goOn M sem E F (Tree.go c)).Q}
    {B N : Finset 𝔸}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F (Sum.map id τ) (Tree.go c) θ pre gh x (D, σr, q) l)
    (hI : S4At M sem E own G Rs F Jr J c c' τ sd t ot u Ls θ pre x (D, σr, q) l)
    (a : 𝔸) (p : Part 𝔸 W Fml)
    (hrs : RsThr M sem (Env.liberal M sem E F) (Tree.go c) q B N (.node (.stop a p)) q') :
    θ a ∈ x.priv :=
  proof_mh_stop g3 H hat hI a p hrs

/-- Reduce the move guards to two giving-name conditions and exclusion of a loop stop. -/
theorem s4MoveHypOk_of (g1 : S4SideGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (g2 : S4ContGiveOk M sem E own G Rs F Jr J J' sd c c' τ)
    (g3 : S4LoopNoStopOk M sem E own G Rs F Jr J J' sd c c' τ) :
    S4MoveHypOk M sem E own G Rs F Jr J J' sd c c' τ :=
  proof_s4MoveHypOk_of g1 g2 g3

end

end SSA.V76b54c82.SC.Pool
