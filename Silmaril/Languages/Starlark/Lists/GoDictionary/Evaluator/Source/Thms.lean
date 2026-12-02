module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Refinement

public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source

/-- A projected result agrees with canonical source execution, including
publication, the first runtime error, and the full reached store. -/
theorem runUtf8_refines (seed : TextHash.Seed) (source : ByteArray)
    (out : Modules.Result Modules.Published)
    (observed : (runUtf8 seed source).map Result.toCanonical = .ok (some out)) :
    Frontend.Module.runUtf8 source = .ok out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.runUtf8_refines seed source out observed

end Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source
