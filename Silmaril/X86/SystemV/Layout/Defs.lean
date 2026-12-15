module

public import Silmaril.X86.SystemV.Defs
public import Silmaril.Prelude.CLayout.Defs

/-! # LP64 geometry and the named struct certificate -/

@[expose] public section
namespace Silmaril.X86.SystemV

abbrev aggregateLayout {n : Nat} (r : CLayout.Record ScalarABI.CScalar n) : CLayout.Layout n :=
  r.defaultLayout

/-- The legacy recipe asserts disjointness. It can describe only a struct.
Field indices carry identity even when names repeat. -/
def AggregateLayout.ofStruct {n : Nat} (l : CLayout.Layout n) (_ : l.kind = .struct)
    (name : String) (names : Fin n → String) : AggregateLayout :=
  ⟨name, l.size, l.alignment, List.ofFn fun i =>
    ⟨names i, l.offset i, (l.member i).size, (l.member i).align⟩⟩

end Silmaril.X86.SystemV
