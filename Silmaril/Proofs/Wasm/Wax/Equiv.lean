module

public import Silmaril.Wasm.Wax.Equiv.Defs
public import Silmaril.Wasm.Wax.Elab.Defs

/-! # Proofs: the lowering respects sugar equivalence

See `Silmaril.Wasm.Wax.Equiv.Thms` for the statements.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Proofs

theorem desugarList_append : ∀ (a b : List Instr),
    desugarList (a ++ b) = desugarList a ++ desugarList b
  | [], _ => by simp [desugarList]
  | i :: is, b => by simp [desugarList, desugarList_append is b]

theorem desugar_lowerWhile (l : Option String) (c : Instr) (s : Option Instr) (b : List Instr) :
    desugar (lowerWhile l c s b) = lowerWhile l (desugar c) (desugarOpt s) (desugarList b) := by
  cases s <;> cases l <;>
    simp [lowerWhile, desugar, desugarList, desugarOpt, desugarOptList, desugarList_append]

theorem desugar_compoundExpansion (x : String) (op : Binop) (v : Instr) :
    desugar (compoundExpansion x op v) = compoundExpansion x op (desugar v) := by
  simp [compoundExpansion, desugar]

mutual
theorem step_desugar : ∀ (a b : Instr), Step a b → desugar a = desugar b
  | _, _, .while_ l c s b => by rw [desugar, desugar_lowerWhile]
  | _, _, .compound x op v => by rw [desugar, desugar_compoundExpansion]
  | _, _, .block h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .loop h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .whileCond h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .whileStep h => by simp only [desugar, stepOpt_desugar _ _ h]
  | _, _, .whileBody h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .ifCond h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .ifThen h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .ifElse h => by simp only [desugar, desugarOptList, steps_desugar _ _ h]
  | _, _, .set (op := op) h => by
    cases op <;> simp only [desugar, compoundExpansion, step_desugar _ _ h]
  | _, _, .tee h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .callee h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .callArgs h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .tailCallee h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .tailCallArgs h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .cast h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .test h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .nonNull h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .struct h => by simp only [desugar, stepFields_desugar _ _ h]
  | _, _, .structGet h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .structSetL h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .structSetR h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayInit h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayLen h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayDefault h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayFixed h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .arrayGetA h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arrayGetI h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arraySetA h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arraySetI h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .arraySetV h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .binopL h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .binopR h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .unop h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .let_ h => by simp only [desugar, stepOpt_desugar _ _ h]
  | _, _, .br h => by simp only [desugar, stepOpt_desugar _ _ h]
  | _, _, .brIf h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brTable h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brOnNull h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brOnNonNull h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brOnCast h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .brOnCastFail h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .return_ h => by simp only [desugar, stepOpt_desugar _ _ h]
  | _, _, .sequence h => by simp only [desugar, steps_desugar _ _ h]
  | _, _, .selectC h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .selectA h => by simp only [desugar, step_desugar _ _ h]
  | _, _, .selectB h => by simp only [desugar, step_desugar _ _ h]

theorem steps_desugar : ∀ (a b : List Instr), Steps a b → desugarList a = desugarList b
  | _, _, .head h => by simp only [desugarList, step_desugar _ _ h]
  | _, _, .tail h => by simp only [desugarList, steps_desugar _ _ h]

theorem stepOpt_desugar : ∀ (a b : Option Instr), StepOpt a b → desugarOpt a = desugarOpt b
  | _, _, .some h => by simp only [desugarOpt, step_desugar _ _ h]

theorem stepFields_desugar : ∀ (a b : List (String × Option Instr)), StepFields a b →
    desugarFields a = desugarFields b
  | _, _, .head h => by simp only [desugarFields, stepOpt_desugar _ _ h]
  | _, _, .tail h => by simp only [desugarFields, stepFields_desugar _ _ h]
end

theorem sugarEq_desugar {a b : Instr} (h : SugarEq a b) : desugar a = desugar b := by
  induction h with
  | rel _ _ h => exact step_desugar _ _ h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem moduleStep_desugar {m m' : Module} (h : ModuleStep m m') :
    desugarModule m = desugarModule m' := by
  induction h with
  | head h =>
    cases h with
    | func h => simp [desugarModule, desugarField, steps_desugar _ _ h]
    | global h => simp [desugarModule, desugarField, step_desugar _ _ h]
  | tail _ ih =>
    simp only [desugarModule, List.map_cons] at ih ⊢
    rw [ih]

theorem moduleSugarEq_desugar {m m' : Module} (h : ModuleSugarEq m m') :
    desugarModule m = desugarModule m' := by
  induction h with
  | rel _ _ h => exact moduleStep_desugar h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem lower_of_moduleSugarEq {m m' : Module} (h : ModuleSugarEq m m') : lower m = lower m' := by
  unfold lower
  rw [moduleSugarEq_desugar h]

end Silmaril.Wasm.Wax.Proofs
