module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ClosurePair.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ClosurePair

/-- Admission certifies the straight-line stores and both local return reads. -/
theorem check_sound {layout : Core.Closure.Layout} {body : Core.Closure.Executor.Body layout}
    {known : Fin layout.locals → Bool} (checked : (check body known).isSome) : Returns body known :=
  ((check body known).get checked).down

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ClosurePair
