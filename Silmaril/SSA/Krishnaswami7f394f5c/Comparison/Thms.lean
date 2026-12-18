module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareD.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4Inv.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4Inv.Defs
import Silmaril.Proofs.SSA.Krishnaswami7f394f5c.Comparison

/-!
Silmaril comparisons of Neel Krishnaswami's two forward relations.
These implications concern the same states. They do not supply the
guards for an arbitrary application of S3 or prove stage preservation.
-/

public section
universe u
namespace SSA.V7f394f5c.SC.Pool
open _root_.SSA.Pool
open _root_.SSA.SC.Pool (LibSt)
open Nom SepAlg
open _root_.SSA.V2a3fbcd1.SC.Pool (LzSt)
open _root_.SSA.V4648594c.SC.Pool (BkGh)
open _root_.SSA.Vc314fd3e.SC.Pool (Env.goOn)
open _root_.SSA.Ve2a996fe.SC.Pool (Env.lazyOf)
open scoped Pointwise ProdAlg
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

/-- Forget the common rank of the share witnesses. -/
theorem ShClause.previous {X : Type u} {σ : Cfg 𝔸 S W Fml X}
    {P : Finset 𝔸} {g : Part 𝔸 W Fml} (h : ShClause σ P g) :
    SSA.V76b54c82.SC.Pool.ShClause σ P g :=
  ShClause.proof_previous h

/-- The earlier exclusion of all token names implies exclusion of lock cells. -/
theorem NoExp.of_previous {X Q : Type u} {σ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y Q}
    (h : SSA.V76b54c82.SC.Pool.NoExp sem σ g pre y) : NoExp sem σ g pre y :=
  NoExp.proof_of_previous h

/-- Keep the states fixed and forget the rank. -/
theorem FwdAtW.previous (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.V76b54c82.SC.Pool.FwdAtW M sem E own G Rs F τz d θ pre gh x r l :=
  FwdAtW.proof_previous h

/-- Keep the states fixed and forget the inductive reason and rank. -/
theorem FwdAt.previous (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.V76b54c82.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l :=
  FwdAt.proof_previous h

/-- Retain the mark, unmarked tail, renaming agreement and prediction link. -/
theorem FwdMoveTo.previous {D B N : Finset 𝔸} {start ek : Prop}
    {q : (Env.goOn M sem E F d).Q} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (h : FwdMoveTo M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r l) :
    SSA.V76b54c82.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ pre start D acc r l :=
  FwdMoveTo.proof_previous h

/-- Retain the mark, unmarked tail, renaming agreement and prediction link. -/
theorem FwdMoveToW.previous {D B N : Finset 𝔸} {start ek : Prop}
    {q : (Env.goOn M sem E F d).Q} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (h : FwdMoveToW M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r l) :
    SSA.V76b54c82.SC.Pool.FwdMoveToW M sem E own G Rs F τz d θ pre start D acc r l :=
  FwdMoveToW.proof_previous h

end SSA.V7f394f5c.SC.Pool
