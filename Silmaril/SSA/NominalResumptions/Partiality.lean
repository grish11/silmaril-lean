module

public import Silmaril.SSA.NominalResumptions.Extensive
public import Silmaril.SSA.NominalResumptions.Names

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open ResumptionModel
namespace Partiality
variable {A : Type} [DecidableEq A] [Infinite A] {X : NomSet A}

/-- One test, with at most one successful exit. -/
abbrev tests (A : Type) : Profile A where
  I := Unit
  P _ := Unit
  L _ := Unit
  K _ := Unit

/-- Read a return under the empty binder. Use the infinity bit to
distinguish the unique divergence from every return. -/
def read : (partiality A).obj.monad.obj X → Seg.NObs A Unit Unit X
  | .inl x => .ret (Res.mk ∅ (x, ()))
  | .inr _ => ⟨∅, ∅, True⟩

end Partiality

end Silmaril.SSA.NominalResumptions
