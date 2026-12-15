module

public import Silmaril.Calculi.SSABridge.Examples.Defs
public import Silmaril.Calculi.SSABridge.Regions.Thms
public import Silmaril.Calculi.SSABridge.Fragments.Thms

/-! # Binder order, feedback and annotation erasure -/

public section

namespace Silmaril.Calculi.SSABridge.Examples

open Isotope

variable {S : SSA.Sig}

theorem capture_code (A B C : S.Ty) :
    toIter (capture A B C) = .let₂ (.bv 1) (.pair (.bv 2) (.bv 1)) := rfl

theorem oneRetry_eval {α σ : Type} (A : S.Ty)
    (instr : Op S → Value α → σ → Value α → σ → Prop) (env : LambdaSSA.Semantics.Env α) (s : σ) :
    LambdaSSA.Semantics.Region.Eval instr env (toRegion (oneRetry A)) s 0 (env 0) s := by
  refine (toRegion_eval_iff _ (bound := fun i => env i.val) (fun _ => rfl)).2 ⟨rfl, ?_⟩
  exact .iter (.inl .unit) (.step (.case_inl .bv (.inr (.inr .unit)))
    (.done (.case_inr .bv (.inl .bv))))

theorem discardTag_same_code (A B : S.Ty) : toIter (discardTag A) = toIter (discardTag B) := rfl

theorem discardTag_distinct :
    discardTag (S := S) .unit ≠ discardTag (S := S) .zero := by
  intro h
  cases h

end Silmaril.Calculi.SSABridge.Examples
