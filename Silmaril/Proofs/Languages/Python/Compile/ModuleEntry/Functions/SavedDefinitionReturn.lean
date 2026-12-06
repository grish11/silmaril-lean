module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Defs

public section

namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions

open Silmaril.Languages.Python
open Compile.ModuleEntry.Functions

theorem savedDefinitionCollector_readback {scope : Source.Scope} {declaration : List Source.Parameter}
    {source : List Source.Stmt} {parameters : Core.Closure.Parameters (Compile.Closure.frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (checked : savedDefinitionCollector? scope declaration source = some ⟨parameters, saved⟩) :
    ∃ result, source = [.return_ (some result)] ∧ savedLambdaReturn scope declaration result = true ∧
      Compile.Closure.Body.savedIntCollector? scope declaration = some ⟨parameters, saved⟩ := by
  unfold savedDefinitionCollector? savedDefinitionReturn? at checked
  split at checked
  next result =>
    simp only [Option.bind_some, savedLambdaCollector?] at checked
    split at checked
    · exact ⟨result, rfl, ‹_›, checked⟩
    · contradiction
  next => contradiction

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions
