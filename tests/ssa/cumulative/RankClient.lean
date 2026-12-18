module

import Silmaril.SSA.KrishnaswamiCurrent.Thms
import Silmaril.SSA.StageBatch.Thms
import Silmaril.SSA.StageDemand.Heap.Thms
import Silmaril.SSA.StageForward.Thms
import Silmaril.SSA.StageLink.Thms

/-! Independent and cumulative results at their respective names. -/

#check SSA.Pool.StageLink.feedback
#check SSA.Pool.StageBatch.eventually_inf
#check SSA.Pool.StageDemand.Example.not_batchProgress
#check SSA.Pool.StageForward.alternative
#check SSA.V76b54c82.SC.Std.stageBackDivOk_std
#check SSA.V7f394f5c.SC.Std.unif_std_of_forward_runs
#check SSA.V7f394f5c.SC.Std.unif_std_of_keep
#check SSA.V7f394f5c.SC.Std.unif_std
#check SSA.V7f394f5c.SC.Pool.fwdRunOk
#check SSA.V7f394f5c.SC.Pool.s4KeepOk
#check SSA.V7f394f5c.SC.Pool.MvRec.link
#check SSA.V7f394f5c.SC.Pool.CpReason.rec
#check SSA.V7f394f5c.SC.Pool.ShClause.previous
#check SSA.V7f394f5c.SC.Pool.FwdAtW.previous
#check SSA.V7f394f5c.SC.Pool.FwdMoveToW.previous

namespace SSA.V7f394f5c.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

open _root_.SSA.SC.Pool (Env.liberal LibSt)
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt SafeActs)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.V76b54c82.SC.Pool (FwdHyp)
open _root_.SSA.V79f482db.SC.Pool (CopyKept)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open _root_.SSA.Ve4af7af9.SC.Pool (TakesOut)

/-- Exclusion of all token names suffices at the new lock-cell boundary. -/
private theorem exposure {X Q : Type u} (sem : Fml → Set (Part 𝔸 W Fml))
    (σ : Cfg 𝔸 S W Fml X) (g : Part 𝔸 W Fml) (pre : List (𝔸 × 𝔸))
    (y : LzSt 𝔸 S W Fml Y Q) (h : SSA.V76b54c82.SC.Pool.NoExp sem σ g pre y) :
    NoExp sem σ g pre y :=
  NoExp.of_previous h

/-- Use the new starting relation and every guard to obtain the preceding conclusion. -/
private theorem guardedStep (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
  FwdHyp M sem E own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (r r' : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
    FwdAt M sem E own G Rs F τz d θ pre gh x r l →
    (sys M sem (Env.goOn M sem E F d)).step r r' →
    CopyKept θ pre x r.2.1 r'.2.1 → SafeActs M l.2.1 →
    (r.2.2.1.pool ≠ FMap.empty → r'.2.1.out = FMap.empty) →
    ∃ (θ' : FinPerm 𝔸) (gh' : BkGh 𝔸)
      (l' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q),
      (sys M sem (Env.lazyOf M sem E G Rs F)).step l l' ∧ l'.2.2 = l.2.2 ∧
      (∀ a ∈ r.1, θ a ∈ l.1 → θ' a = θ a) ∧
      SSA.V76b54c82.SC.Pool.FwdAt M sem E own G Rs F τz d θ' pre gh' x r' l' := by
  intro H θ pre gh x r r' l atR step copies safe out
  obtain ⟨θ', gh', l', left, eq, agree, result⟩ :=
    fwdStepOk E own G Rs F τz d Jr H θ pre gh x r r' l atR step copies safe out
  exact ⟨θ', gh', l', left, eq, agree, FwdAt.previous result⟩

/-- Use the new starting relation and every guard to obtain the preceding conclusion. -/
private theorem guardedMove (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : SSA.Pool.Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸) (G : Finset 𝔸)
    (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) (Jr : Zr → Part 𝔸 W Fml → Prop) :
  FwdHyp M sem E own G Rs F τz d Jr →
  ∀ (θ : FinPerm 𝔸) (pre : List (𝔸 × 𝔸)) (gh : BkGh 𝔸)
    (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (D : Finset 𝔸) (σr σr' : Cfg 𝔸 S W Fml Zr) (q q' : (Env.goOn M sem E F d).Q)
    (B N : Finset 𝔸) (lb : MvLbl 𝔸 W Fml Zr) (z : Part 𝔸 W Fml)
    (l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) (acc : Bool),
    FwdAt M sem E own G Rs F τz d θ pre gh x (D, σr, q) l →
    FitsAt sem σr q.2.1 z → (Env.goOn M sem E F d).move q B N lb acc q' →
    Move sem σr q.2.1 lb σr' q'.2.1 → Fits sem σr' q'.2.1 → Disjoint B (D ∪ supp (𝔸 := 𝔸) z.1) →
    (∀ l₀ : MvLbl 𝔸 W Fml Y, LRel NoRes lb l₀ →
        BsEnv sem (Env.liberal M sem E F) q B N l₀ acc q' →
      CopyKept θ pre x σr σr' ∧ Disjoint (θ • lb).given x.env.free) →
    (∀ lz : MvLbl 𝔸 W Fml Z,
        RsThr M sem (Env.liberal M sem E F) d q B N lb q' → TakesOut pre x (θ • lb) →
        LRel (fun (z : Zr) (z' : Z) => z' = τz z) (θ • lb) lz →
      Disjoint lz.given x.env.free) →
    (∀ (a : 𝔸) (p : Part 𝔸 W Fml), RsThr M sem (Env.liberal M sem E F) d q B N lb q' →
      lb = .node (.stop a p) → θ a ∈ x.priv) →
    (∀ (s : 𝔸) (z : Zr) (p : Part 𝔸 W Fml), σr.out.val s = some (z, p) → Jr z p) →
    q'.1.out = FMap.empty → (q.1.pool ≠ FMap.empty → q'.1.pool ≠ FMap.empty) →
    (q'.1.pool ≠ FMap.empty → σr'.out = FMap.empty) →
    SSA.V76b54c82.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ pre (q.1.pool = FMap.empty) D acc
      (D ∪ N ∪ supp (𝔸 := 𝔸) z.1, σr', q') l := by
  intro H θ pre gh x D σ σ' q q' B N lb z l acc atR fits env move after fresh
    copies takes stop out out' nonempty outR
  exact FwdMoveTo.previous
    (fwdMoveOk E own G Rs F τz d Jr H θ pre gh x D σ σ' q q' B N lb z l acc atR
      fits env move after fresh copies takes stop out out' nonempty outR)

section
variable {A A' : Type u} [Nominal 𝔸 A] [Nominal 𝔸 A'] {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
    {own : W → Finset 𝔸} {G : Finset 𝔸}
    {Rs : Y ⊕ A' → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
    {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
    {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- The prediction uses the *later* renaming and the *earlier* known-name set. -/
private theorem stageKnowledge :
    ∀ t ot u u' Ls Ls' θ pre gh x r l θ' pre' gh' x' r' l',
      S4Ctx M sem E own G Rs F Jr J J' sd c c' τ .cont t ot u u' Ls Ls' θ pre gh x r l
        θ' pre' gh' x' r' l' → ∀ b ∈ pre', θ'⁻¹ b.2 ∈ u.1 :=
  i2StageKnOk

private theorem guardedStage :
    S4KeepOk M sem E own G Rs F Jr J J' sd c c' τ ∧
    FwdRunOk M sem E own G Rs F Jr J J' sd c c' τ :=
  ⟨s4KeepOk, fwdRunOk⟩

end

end SSA.V7f394f5c.SC.Pool

namespace SSA.StageApplicability

open Designated Designated.SC Designated.Ref Designated.SC.Std
open V029ee33c.Ref (CRule)
open Nom SepAlg
open scoped Pointwise ProdAlg

/-- The inherited level result for prog3 admits and excludes the same rule. -/
private theorem incompatible (R : Bool → V029ee33c.Ref.CRule → Prop)
    (exclude : ¬ R false .roInvTot)
    (admitRules : ∀ b c, V029ee33c.Ref.CRule.NoDet c → R b c) : False :=
  exclude (admitRules false .roInvTot (by decide))

#print axioms incompatible
#check SSA.V7f394f5c.SC.Std.prog3_ctxEq_ofLaws_lvl

/-- The earlier theorem has exactly the wanted conclusion with neither premise. -/
private theorem prog3 (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem
      (regTy lty7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (Designated.SC.Std.prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  SSA.V029ee33c.SC.Std.prog3_ctxEq

end SSA.StageApplicability
