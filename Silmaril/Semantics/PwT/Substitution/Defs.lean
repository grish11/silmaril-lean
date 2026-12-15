module

public import Silmaril.Semantics.PwT.Formula.Defs

/-!
# Event-register substitutions

Adapted from weakmemory/pwt, AuxDef.v and Language.v (MIT, see `NOTICES/PwT`).
-/

@[expose] public section

namespace Silmaril.Semantics.PwT

universe u v

/-- Coq's `func_list`. Repeated identical entries are allowed. -/
def Functional {α : Type u} {β : Type v} (xs : List (α × β)) : Prop :=
  ∀ {k u v}, (k, u) ∈ xs → (k, v) ∈ xs → u = v

/-- As in `Formula.substERegValList`, the rightmost binding takes effect first. -/
def Expr.substERegValList (xs : List (Event × Value)) (m : Expr) : Expr :=
  xs.foldr (fun ev n => n.substEReg ev.1 (.val ev.2)) m

end Silmaril.Semantics.PwT
