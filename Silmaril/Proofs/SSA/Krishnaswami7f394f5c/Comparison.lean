module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwdShareD.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4Inv.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyFwd.Thms
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4Inv.Defs

/-! Proofs of the Silmaril comparisons at `7f394f5c`. -/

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

theorem ShClause.proof_previous {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {X : Type u} {σ : Cfg 𝔸 S W Fml X}
    {P : Finset 𝔸} {g : Part 𝔸 W Fml} (h : ShClause σ P g) :
    SSA.V76b54c82.SC.Pool.ShClause σ P g := by
  obtain ⟨ρ, hr⟩ := h
  intro ℓ R p he hp
  obtain ⟨i, hi, hne, _, hc⟩ := hr ℓ R p he hp
  exact ⟨i, hi, hne, hc⟩

theorem NoExp.proof_of_previous {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 Y] {pre : List (𝔸 × 𝔸)}
    {X Q : Type u} {σ : Cfg 𝔸 S W Fml X}
    {g : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y Q}
    (h : SSA.V76b54c82.SC.Pool.NoExp sem σ g pre y) : NoExp sem σ g pre y := by
  intro g₀ g' σ' hj hc ℓ hm hf he
  exact h g₀ g' σ' hj hc ℓ hm hf (Finset.mem_union_left _ (Finset.mem_union_right _ he))

theorem FwdAtW.proof_previous (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.V76b54c82.SC.Pool.FwdAtW M sem E own G Rs F τz d θ pre gh x r l := by
  exact { h with cpShare := ShClause.proof_previous h.cpShare }

theorem FwdAt.proof_previous (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.V76b54c82.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l := by
  refine ⟨FwdAtW.proof_previous h.toFwdAtW, ?_⟩
  intro ℓ R p he hp
  cases h.dirty ℓ R p he hp with
  | name he' _ hn =>
    cases Option.some.inj (he'.symm.trans he)
    exact Or.inl hn
  | cell he' _ hc reason =>
    cases Option.some.inj (he'.symm.trans he)
    obtain ⟨R', p', he'', hp'⟩ := reason.free
    exact Or.inr ⟨_, R', p', hc, hp', he''⟩

theorem FwdMoveTo.proof_previous {D B N : Finset 𝔸} {start ek : Prop}
    {q : (Env.goOn M sem E F d).Q} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (h : FwdMoveTo M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r l) :
    SSA.V76b54c82.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ pre start D acc r l := by
  obtain ⟨θ', pre', gh', x', s, l', hm, _, ht, ha, hat, recd⟩ := h
  refine ⟨θ', pre', gh', x', s, l', hm, ?_, ha, FwdAt.proof_previous hat, (PreLink.mono_dr Finset.inter_subset_left recd.link)⟩
  exact Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ ht

theorem FwdMoveToW.proof_previous {D B N : Finset 𝔸} {start ek : Prop}
    {q : (Env.goOn M sem E F d).Q} {lb : MvLbl 𝔸 W Fml Zr} {acc : Bool}
    (h : FwdMoveToW M sem E own G Rs F τz d θ pre x start D q B N lb acc ek r l) :
    SSA.V76b54c82.SC.Pool.FwdMoveToW M sem E own G Rs F τz d θ pre start D acc r l := by
  obtain ⟨θ', pre', gh', x', s, l', hm, _, ht, ha, hat, recd⟩ := h
  refine ⟨θ', pre', gh', x', s, l', hm, ?_, ha, FwdAtW.proof_previous hat, (PreLink.mono_dr Finset.inter_subset_left recd.link)⟩
  exact Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ ht

end SSA.V7f394f5c.SC.Pool
