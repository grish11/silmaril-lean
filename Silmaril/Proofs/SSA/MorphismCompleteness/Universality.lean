module

public import Silmaril.SSA.MorphismCompleteness.Allocation
public import Silmaril.SSA.MorphismCompleteness.Interleaved
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-!
# A failure of C1 for every class containing the standard heap

New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/projects/compilers/ssa-morphism-models.md` for the exact hypotheses.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.Allocation.Proofs

open _root_.SSA Ref Nom SepAlg Std AllocationFreshness
open AssertionCompleteness (realize)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Model N sig W} {Γ : Ctx sig}

/-- An equivariant relation cannot single out a name outside the support
of all its parameters. Here those parameters are a location and a state. -/
theorem fresh_remainder (A : World) (γ : A.interp.model.env Γ)
    (x : A.interp.model.ty Loc) (g : A.interp.State)
    (h : Disjoint (supp (𝔸 := A.interp.Names) x) (supp g)) :
    g ∈ (remainder A.cells).sat (γ, x) := by
  rintro ⟨y, ne, ref, unique⟩
  change ¬ _ = _ at ne
  simp only [Model.val, Model.var] at ne
  let R := refers A.cells (Γ := [Loc, Loc]) (.var .z) (.var (.s .z))
  have hit : g ∈ R.sat (((), x), y) := by
    simpa only [R, refers, Assn.star, Assn.top, Assn.subst, Assn.map,
      Spec.postAt, minimal, Model.val, Model.var] using ref
  have only (z : A.interp.model.ty Loc) (hz : g ∈ R.sat (((), z), y)) : z = x := by
    by_contra hn
    apply unique
    refine ⟨z, ?_, ?_⟩
    · simpa only [R, refers, Assn.star, Assn.top, Assn.subst, Assn.map,
        Spec.postAt, minimal, Model.val, Model.var] using hz
    · change ¬ _ = _
      simpa only [Model.val, Model.var] using hn
  have sub : supp (𝔸 := A.interp.Names) x ⊆ supp y ∪ supp g := by
    apply supp_subset
    intro π hp
    have hy : π • y = y := smul_eq_of_fixes_supp (fun a ha => hp a (Finset.mem_union_left _ ha))
    have hg : π • g = g := smul_eq_of_fixes_supp (fun a ha => hp a (Finset.mem_union_right _ ha))
    have hz : π • g ∈ R.sat (((), π • x), π • y) := R.smul_mem π _ _ hit
    rw [hy, hg] at hz
    exact only _ hz
  obtain ⟨b, hb⟩ := A.nonempty x
  exact (Finset.mem_union.mp (sub hb)).elim
    (Finset.disjoint_left.mp (A.apart x y (Ne.symm ne)) hb) (Finset.disjoint_left.mp h hb)

/-- A semantic strengthening for the validity proof only. -/
private def strong (C : Cells I) : Spec I .alloc where
  G := .unit
  pre := fun _ _ => Set.univ
  post := fun v _ x => (C.star (remainder C)).sat (((), v), x)
  pre_smul := fun _ _ _ _ _ => trivial
  post_smul := fun π v _ x w => (C.star (remainder C)).smul_mem π (((), v), x) w

private theorem strong_valid (A : World) : (strong A.cells).Valid True := by
  intro a b h _ g w hj
  obtain ⟨O, step, ne, good⟩ := A.alloc a b emp rfl w w (join_comm (join_emp w))
  refine ⟨O, step, ne, ?_⟩
  intro o ho
  obtain ⟨B, x, c, z, eq, avoid, add, cell, sub, fresh⟩ := good o ho
  obtain ⟨ch, own, frame⟩ := join_assoc' add hj
  rw [NomSepAlg.supp_emp, Finset.union_empty, A.w1 _ _ _ hj, ← Finset.union_assoc] at avoid
  have hx : Disjoint (supp (𝔸 := A.interp.Names) x) (supp h) :=
    avoid.mono (fresh trivial) (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  refine ⟨B, x, ch, z, eq, avoid, frame, ⟨c, h, cell, fresh_remainder A (Γ := [Value]) ((), a) x h hx, own⟩, ?_, fresh⟩
  rw [supp_prod, A.w1 _ _ _ own, ← Finset.union_assoc, ← supp_prod]
  rw [NomSepAlg.supp_emp, Finset.union_empty] at sub
  exact (Finset.union_subset_union sub (Finset.Subset.refl _)).trans
    (Finset.union_right_comm _ _ _).subset


/-- Universal framed validity. Pure constructors, actions, heaps and
points-to can vary. This uses only the displayed properties of `World`. -/
theorem valid (A : World) :
    EqReg (.arr Loc (post A.cells) .one) (realize A.interp.model (direct (Γ := Γ)))
      (realize A.interp.model indirect) .top := by
  let I := A.interp.model
  let L : LTyR I Γ (.arr Loc) := .arr Loc (post A.cells) .one
  let v : Tm sig .pure Γ Value := .pop (S := sig) (.num 0) .unit
  let sp := strong A.cells
  have jump : ValidReg .part L.wk (.app .stoup (.var .z))
      ((sp.postAt v .unit).star (Assn.emp (Γ := Γ)).wk) Fx.one := by
    apply (ValidReg.app (ValidLab.stoup .part L.wk) (.var .z)).conseq
    rintro ⟨γ, x⟩ w ⟨h, _, hh, rfl, hj⟩
    obtain rfl := join_func hj (join_emp h)
    simpa only [sp, strong, post, v, remainder, refers, Assn.and, AssertionCompleteness.neg,
      Assn.eq, Assn.ex, Assn.pure, Assn.star, Assn.top, Assn.subst, Assn.map, minimal, Spec.postAt,
      Model.val, Model.var] using hh
  have step := ValidReg.op A.equivariant A.noInvent A.w1 sp (strong_valid A)
    (ro := False) (det := False) False.elim False.elim v .unit jump
  have t : TypReg L (realize I direct) .top :=
    (step.conseq (fun _ w _ => ⟨w, emp, trivial, rfl, join_emp w⟩)).typ
  have same (γ : I.env Γ) : (realize I indirect).den γ = (realize I direct).den γ := by
    change Tree.bind _ (fun x => Tree.ret (I.val (Γ := Loc :: Γ) (.var .z) (γ, x))) = _
    simp only [Model.val, Model.var, Tree.bind_ret]
  refine ⟨validReg_none_iff.mpr t, validReg_none_iff.mpr ?_, ?_⟩
  · intro γ
    rw [same]
    exact t γ
  · intro γ h hh g w hj
    rw [same]

end Silmaril.SSA.MorphismCompleteness.Allocation.Proofs
