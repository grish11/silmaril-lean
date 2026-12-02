module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs
import Silmaril.Proofs.Logic.Milawa.Level4.Wrapper

public section

namespace Silmaril.Milawa.Level4.Wrapper

theorem check_iff (ctx : Context) : check ctx = true ↔ Facts ctx :=
  Proofs.check_iff ctx

theorem Facts.caseSplit {ctx : Context} (facts : Facts ctx) : CaseSplit.Obligations ctx :=
  ⟨facts.ifArity, facts.theorems _ (by simp [requiredTheorems, addedTheorems])⟩

end Silmaril.Milawa.Level4.Wrapper
