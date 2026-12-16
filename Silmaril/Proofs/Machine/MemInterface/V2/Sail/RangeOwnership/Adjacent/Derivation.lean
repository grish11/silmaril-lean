module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std _root_.SSA.Nom _root_.SSA.SepAlg
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] [Infinite A]

-- Adapt Krishnaswami's Std.child1_der to two inputs.
private theorem child_der (μ : Mode) :
    CDerOn (specs A) (eff A) (ax A) CRule.NoEqEffect (.reg μ
      (.arr .unit ((Ref.obsA (thr A) (.unit :: inputs) 0 ∅).star (cellF .z 1).wk.assn) Fx.one)
      child ((Ref.obsA (thr A) inputs 0 ∅).star (cellF .z 0).assn) eff1c) := by
  unfold child eff1c
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.write) (.pair (.var .z) (numT 1)) .unit
    (F := Ref.obsA (thr A) _ 0 ∅) ?_)
    (entails_frame (liftA _ (pt (.var .z) (numT 0))) (Ref.obsA _ _ 0 ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [cellF_assn]; exact star_comm _ _)
      (by rw [write_preAt]))
  refine CDerOn.exit (fun _ h => h) μ .unit (Fx.le_refl _) fun γ q hq => ?_
  obtain ⟨p₁, p₂, h₁, h₂, hj⟩ := hq
  refine ⟨p₂, p₁, h₂, ?_, join_comm hj⟩
  rw [write_postAt] at h₁
  change p₁ ∈ (cellF .z 1).assn.sat γ.1
  rw [cellF_assn]
  exact h₁

theorem derived (μ : Mode) :
    CDerOn (specs A) (eff A) (ax A) CRule.NoEqEffect
      (.reg μ (.arr (Ty.base SBase.val) post Fx.one) program pre effect) := by
  unfold program pre effect
  refine CDerOn.forkObs (fun _ h => h) μ (fun _ => thr_precise _) (fun _ => thr_noHeld _) (child_der μ) ?_
  -- Frame the join handle and the obligation token around the parent's write.
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.write)
    (.pair (.var (.s (.s .z))) (numT 2)) .unit
    (F := (handle (.var .z) (cellF .z 1).wk).star (Ref.obsA (thr A) _ ⊤ ∅)) ?_)
    (entails_frame (liftA _ (pt (.var (.s (.s .z))) (numT 0))) _
      (liftA_mono (pt_entails_ptAny _ _))
      (by rw [wk_star, cellF_assn, liftA_wk, pt_wk_num, obsA_wk]; exact star_left_comm _ _ _)
      (by rw [write_preAt]))
  refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h) μ (Q := (cellF .z 1).wk.wk)
    (F := (cellF (.s (.s (.s .z))) 2).assn) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by
      rw [write_postAt, pt_wk_num, wk_star, obsA_wk, handle_wk, cellF_assn]
      rw [star_comm, star_comm (handle _ _)]))
  refine CDerOn.conseq (by decide) μ (CDerOn.op (by decide) μ (f := SEOp.read)
    (.var (.s (.s .z))) (numT 1) (F := (Ref.obsA (thr A) _ ⊤ ∅).star (cellF (.s (.s (.s .z))) 2).assn) ?_)
    (entails_of_eq (by
      rw [assn_wk, assn_wk, cellF_assn, liftA_wk, pt_wk_num, liftA_wk, pt_wk_num, read_preAt, star_assoc]
      exact star_left_comm _ _ _))
  refine CDerOn.exit (fun _ h => h) μ (.var .z) (Fx.le_refl _) fun γ q hq => ?_
  rw [read_postAt_num, liftA_star, pt_wk_num] at hq
  unfold post
  rw [cellF_assn, cellF_assn]
  rw [cellF_assn] at hq
  obtain ⟨p, r, ⟨p₁, p₂, ⟨h₁, e₁, u₁⟩, ⟨h₂, e₂, u₂⟩, hp⟩,
    ⟨r₁, r₂, h₃, ⟨h₄, e₄, u₄⟩, hr⟩, hj⟩ := hq
  refine ⟨p, r, ⟨p₁, p₂, ⟨?_, e₁, u₁⟩, ⟨?_, e₂, u₂⟩, hp⟩, ⟨r₁, r₂, h₃, ⟨?_, e₄, u₄⟩, hr⟩, hj⟩
  · rw [mem_isNum] at h₁ ⊢; rw [Std.val_var_z]; exact h₁
  · rw [mem_pt, val_numT] at h₂ ⊢; simpa only [Std.val_var_s, Std.val_var_z] using h₂
  · rw [mem_pt, val_numT] at h₄ ⊢; simpa only [Std.val_var_s, Std.val_var_z] using h₄

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Adjacent.Proofs
