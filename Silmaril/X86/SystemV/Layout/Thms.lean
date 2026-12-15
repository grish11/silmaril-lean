module

public import Silmaril.X86.SystemV.Layout.Defs
public import Silmaril.Prelude.CLayout.Thms
import Silmaril.Proofs.X86.SystemV.Layout.Struct

public section
namespace Silmaril.X86.SystemV

/-- Positivity is the legacy certificate's extra requirement on field widths. -/
theorem AggregateLayout.ofStruct_wellFormed {n : Nat} (l : CLayout.Layout n)
    (h : l.kind = .struct) (name : String) (names : Fin n → String)
    (pos : ∀ i, 0 < (l.member i).size) :
    (AggregateLayout.ofStruct l h name names).WellFormed :=
  Proofs.X86.SystemV.Layout.ofStruct_wellFormed l h name names pos

end Silmaril.X86.SystemV
