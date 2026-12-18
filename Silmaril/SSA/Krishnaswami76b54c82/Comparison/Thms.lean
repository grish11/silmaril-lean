module

public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Defs
public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyFwd.Defs
import Silmaril.Proofs.SSA.Krishnaswami76b54c82.Comparison

/-!
# Comparing Krishnaswami's simulations on the same states

Silmaril supplies the implications below. No change of carrier or renaming
is necessary. These are pointwise comparisons, with no claim that the
old move premises imply the new ones.
-/

public section
universe u
namespace SSA.V76b54c82.SC.Pool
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

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- Binding a return recovers the earlier backward merge condition in both directions. -/
theorem BackLib.iff_previous {Q : Type u} {fz : Z → Y} {U Pc D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {o x' : LibSt 𝔸 S W Fml Y Q} {gE : Part 𝔸 W Fml} :
    BackLib (fun z => Tree.ret (fz z)) U Pc D σ o gE x' ↔
      SSA.V35c1ddb8.SC.Pool.BackLib fz U Pc D σ o gE x' :=
  ⟨fun h => { h with pool := h.pool }, fun h => { h with pool := h.pool }⟩

/-- Entry adds exactly the separation of active and returned IDs from the old observer. -/
theorem PreStart.iff_previous {D sn : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {g : Part 𝔸 W Fml} {o : LibSt 𝔸 S W Fml Y E.Q} :
    PreStart M sem E G Rs F D σ g o sn ↔
      SSA.Ve2a996fe.SC.Pool.PreStart M sem E G Rs F D σ g o sn ∧
        Disjoint (σ.pool.dom ∪ σ.out.dom) (o.pool.pool.dom ∪ o.pool.out.dom ∪ o.priv) :=
  ⟨fun h => ⟨{ h with known := h.known }, h.apart⟩,
    fun ⟨h, ha⟩ => { h with apart := ha }⟩

/-- Forget copy sharing, the loose-handle condition and entry disjointness. -/
theorem FwdAtW.previous (h : FwdAtW M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.Vf590ad4c.SC.Pool.FwdAtW M sem E own G Rs F τz d θ pre gh x r l :=
  proof_previous h

/-- Either remaining reason to retain a free copy is a reason in the old relation. -/
theorem FwdAt.previous (h : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    SSA.Vf590ad4c.SC.Pool.FwdAt M sem E own G Rs F τz d θ pre gh x r l :=
  ⟨h.toFwdAtW.previous, fun ℓ R p he hp => (h.dirty ℓ R p he hp).imp_right Or.inl⟩

/-- Forget the link between predictions while preserving the mark, tail and witnesses. -/
theorem FwdMoveTo.previous {D : Finset 𝔸} {acc : Bool} {start : Prop}
    (h : FwdMoveTo M sem E own G Rs F τz d θ pre start D acc r l) :
    SSA.Vf590ad4c.SC.Pool.FwdMoveTo M sem E own G Rs F τz d θ D acc r l := by
  obtain ⟨θ', pre', gh', x', s, l', hm, ht, ha, h', _⟩ := h
  exact ⟨θ', pre', gh', x', s, l', hm, ht, ha, h'.previous⟩

end SSA.V76b54c82.SC.Pool
