module

public import Silmaril.SSA.BaseRuleRepair.Binder.Defs

/-!
# A record equation that cannot be applied at a fresh variable

New comparison for Neel Krishnaswami's *ssa-v2*, base §4.11 and proof §1.9.
The allocation contract is the weaker one of `BaseStructure.Weakening`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.BaseRuleRepair.Proofs

open Ref BaseStructure BaseStructure.Weakening

variable (N : Type) [DecidableEq N] [Infinite N]

local notation "D" => Der (Weakening.specs N) (HeapTypicality.effects N)
local notation "V" => (Ty.base Std.SBase.val)
local notation "B" => (Ty.base Std.SBase.loc)

private theorem closed :
    D (.eqLab (.arr V .top .one) (suspend N (forward (code N)))
      (suspend N (RTm.specTm .emp (result N))) (.arr B .emp .none)) := by
  have d : D (.lab (Γ := []) .part (.arr .unit .emp .none) (.lam (.app .stoup .unit)) (.arr B .emp .none)) := by
    let K := LTyR.arr (I := Std.model N) (Γ := []) .unit .emp Fx.none
    have j := Der.app (Sg := Weakening.specs N) (𝓔 := HeapTypicality.effects N) (m := .part)
      (ε := Fx.none) (.stoup (L := K.wk (A := B))) .unit (Fx.le_refl _)
    exact Der.lam (L := K) j
  exact .congSletLab (closed_label_equation N) d.reflLab

private theorem evaluate (r : RTm (Std.model N) [B] (.arr V) .reg) (γ : (Std.model N).env [B]) :
    (RTm.app (.slet (.lam (r.wk (A := .unit))) (.lam (.app .stoup .unit))) (.var .z)).den γ = r.den γ := by
  simp only [RTm.den, Model.val, Model.var]
  erw [Tree.ret_bind, RTm.den_wk]

/-- Even with both label typings, the pointwise proof step of §1.9
can fail in the full calculus with a valid, imprecise allocation contract. -/
theorem pointwise_failure :
    let L : LTyR (Std.model N) [] (.arr V) := LTyR.arr (I := Std.model N) V .top .one
    let K : LTyR (Std.model N) [] (.arr B) := LTyR.arr (I := Std.model N) B .emp .none
    let t := suspend N (forward (code N))
    let u := suspend N (RTm.specTm .emp (result N))
    D (.lab .part L t K) ∧ D (.lab .part L u K) ∧ D (.eqLab L t u K) ∧
      ¬ D (.eqReg L.wk (.app t.wk (.var .z)) (.app u.wk (.var .z)) .emp) := by
  have e := closed N
  obtain ⟨a, b⟩ := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) e
  refine ⟨a, b, e, fun d => ?_⟩
  have h := Weakening.sound (redirect_der d .z)
  apply separates (RTm.specTm .emp (result N))
  intro γ
  have hh := h.2.2 γ
  change (Std.model N).M.Agree
    ((RTm.app (.slet (.lam ((aimed N).wk (A := .unit))) (.lam (.app .stoup .unit))) (.var .z)).den γ)
    ((RTm.app (.slet (.lam (((RTm.specTm .emp (result N)).wk (A := B)).wk (A := .unit)))
      (.lam (.app .stoup .unit))) (.var .z)).den γ) {SepAlg.emp} at hh
  rwa [evaluate, evaluate] at hh

end SSA.BaseRuleRepair.Proofs
