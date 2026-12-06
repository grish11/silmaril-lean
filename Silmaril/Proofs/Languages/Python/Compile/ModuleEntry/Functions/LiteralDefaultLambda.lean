module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Defs

public section

namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.LiteralDefaultLambda

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions
open Silmaril.Languages.Python.Compile.Closure (frameLayout)

/-- Read back the exact def-style suffix and its source order from the bounded
lambda checker. Selection of the returned formal does not evaluate defaults. -/
theorem savedLambdaDefaults_readback {scope : Source.Scope} {declaration : List Source.Parameter}
    {body : Source.Expr} {parameters : Core.Closure.Parameters (frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (checked : savedLambdaDefaults? scope declaration body = some ⟨parameters, saved⟩) :
    (∃ formal slot, body = .name formal ∧ declaration.any (fun parameter => parameter.name == formal) = true ∧
      ∃ binding, Compile.Closure.Body.lowerSlot scope formal = .ok ⟨.local slot, binding⟩) ∧
    Compile.Closure.Body.savedIntDefaults? scope declaration = some ⟨parameters, saved⟩ ∧
    (declaration.dropWhile (·.defaultValue.isNone)).mapM (fun parameter => match parameter.defaultValue with
      | some (.integer value) => some (Core.Closure.Value.int value)
      | _ => none) = some saved.values := by
  cases body <;> simp [savedLambdaDefaults?] at checked
  rename_i formal
  have nameOK : declaration.any (fun parameter => parameter.name == formal) = true := by simpa using checked.1
  have signature := checked.2
  cases view : Compile.Closure.Body.lowerSlot scope formal with
  | error failure => simp [view] at signature
  | ok result =>
    rcases result with ⟨slot, binding⟩
    cases slot <;> simp [view] at signature
    rename_i slot
    refine ⟨⟨formal, slot, rfl, nameOK, binding, view⟩, signature, ?_⟩
    unfold Compile.Closure.Body.savedIntDefaults? at signature
    split at signature <;> try contradiction
    dsimp at signature
    split at signature <;> try contradiction
    obtain ⟨literals, valuesEq, signature⟩ := Option.bind_eq_some_iff.mp signature
    obtain ⟨_, _, signature⟩ := Option.bind_eq_some_iff.mp signature
    split at signature <;> try contradiction
    exact valuesEq.trans (congrArg (fun result => result.map (fun (p : Σ formals : Core.Closure.Parameters (frameLayout scope),
      Core.Closure.Call.PositionalDefaults formals) => p.2.values)) signature)

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.LiteralDefaultLambda
