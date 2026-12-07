module

public import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Quote
meta import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Defs
public import Lean
public meta import Lean

/-! # Quote compiled safety certificates with direct calls for the kernel

The counterpart of `Spec.Quote` for `SpecApplyInput`: quote the safety input
with the module's first-order definitions as a closed term. Compiled forms are
quoted with `Spec.Quote.quoteForm`, which already covers a call's compiled
data term. Anything outside these shapes is an elaboration error, not a
quotation. -/

public meta section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quote

open Lean Elab Term

/-- Quote a resolved safety input with first-order calls. -/
def quoteSpecApplyInput (input : SpecApplyInput) : TermElabM Lean.Expr := do
  return mkAppN (mkConst ``SpecApplyInput.mk) #[← quoteSpecInput input.safety, ← quoteCallees input.callees]

end Silmaril.Logic.Temporal.TLA.PassReference.Quote
