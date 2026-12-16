module

public import Silmaril.SSA.ContextHoles.Thms
public import Silmaril.SSA.OuterSoundness.Sound

/-! # T3 for both flags via semantic context programs -/

public section

namespace SSA.ContextsComparison.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

section Soundness

variable {A : Type} [DecidableEq A] [Infinite A] {G G' : Ctx sig} {l l' : sig.LTy}
  {K : LTyR (thr A).parts G l} {K' : LTyR (thr A).parts G' l'} {P : CAssn (thr A) G}
  {P' : CAssn (thr A) G'} {r r' : CTm (thr A) G l .reg} {b : Bool}

/-- T3 for typed contexts independently of representation in the original grammar.
Equality includes divergence. No restriction on the equation flag or context rule set. -/
theorem typed_out (h : CDer (specs A) (eff A) (ax A) (.eqReg b K r r' P))
    {C : CCtx (thr A) G l G' l' .reg} {R : CRule → Prop}
    (hc : CCtxDer (specs A) (eff A) (ax A) R K P (.reg K' C P'))
    (γ : (model A).env G') {u g w : Heap A} {o : Obs}
    (hp : (((u, emp), o) : LPart A (Heap A) (thr A).Fml) ∈ P'.sat γ) (hj : Join u g w) :
    (model A).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model A).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model A).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ (model A).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w := by
  obtain ⟨hv, hv', he⟩ := OuterSoundness.region h
  let D := supp (𝔸 := A) γ ∪ supp u ∪ supp g
  have hu : supp u ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hg : supp g ⊆ D := Finset.subset_union_right
  have hγ : supp γ ⊆ D := Finset.subset_union_left.trans Finset.subset_union_left
  have hn : supp (𝔸 := A) ((u, emp) : Part A (Heap A) (thr A).Fml) ⊆ D := by
    rwa [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  obtain ⟨Φ, hΦ, e⟩ := (covers_std hc).region γ hp hγ hn
  have hh := ContextHoles.Program.equiv equivariant noInvent Heap.w1 localAct
    (r := .ofTerm r) (r' := .ofTerm r') hv.has hv'.has (PoolEqAt.equiv hv hv' he) hΦ
  rw [e, e] at hh
  have out := Pool.Equiv.out_closed (Model.mt_equivariant equivariant)
    (Model.mt_noInvent noInvent Heap.w1) Heap.w1 hh hu hg hj
  have rev := Pool.Equiv.out_closed (Model.mt_equivariant equivariant)
    (Model.mt_noInvent noInvent Heap.w1) Heap.w1 hh.symm hu hg hj
  exact ⟨out.1, out.2, rev.2⟩

end Soundness

end SSA.ContextsComparison.Proofs
