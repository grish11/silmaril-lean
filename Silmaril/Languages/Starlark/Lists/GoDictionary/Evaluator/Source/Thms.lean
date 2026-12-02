module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Refinement

public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source

/-- Module execution with a supplied catalog refines the canonical result
and reached state, including when a loaded dictionary is frozen. -/
theorem initialize_refines (program : Functions.Program) (host : Modules.Catalog) (seed : TextHash.Seed)
    (source : Modules.Source) (caller : State) (out : Modules.Result Modules.Published)
    (observed : (initializeModule program host seed source caller).toCanonical = some out) :
    Modules.initializeModule program host source caller = out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.initialize_refines program host seed
    source caller out observed

/-- A projected result agrees with canonical source execution, including
publication, the first runtime error, and the full reached store. -/
theorem runUtf8_refines (seed : TextHash.Seed) (source : ByteArray)
    (out : Modules.Result Modules.Published)
    (observed : (runUtf8 seed source).map Result.toCanonical = .ok (some out)) :
    Frontend.Module.runUtf8 source = .ok out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.runUtf8_refines seed source out observed

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source
