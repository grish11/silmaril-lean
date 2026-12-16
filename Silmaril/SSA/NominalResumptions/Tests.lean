module

public import Silmaril.SSA.NominalResumptions.Segments
public import Silmaril.SSA.NominalResumptions.Final

@[expose] public section

namespace Silmaril.SSA.NominalResumptions

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits

open ResumptionModel

namespace Frames

variable {A : Type} [DecidableEq A] [Infinite A] (D : Frames A) {X : NomSet A}

/-- Metadata gets its own tests. No artificial assumption of finite
or countable many possible infinite coverage sets is necessary. -/
abbrev profile : Profile A where
  I := D.Slot.carrier ⊕ D.Meta.carrier
  P _ := D.Part.carrier
  L _ := Unit
  K _ := D.K

/-- Encode the metadata by a characteristic function. The infinity bit
on metadata tests is a coding device and does not denote divergence. -/
def read (s : D.Segment X) (t : D.profile.I) : Seg.NObs A D.Part Unit X where
  ex := {e | ∃ i, t = Sum.inl i ∧ e.1 = 1 ∧ (i, e.2) ∈ s.val.2}
  dead := ∅
  inf := t = Sum.inr s.val.1

end Frames

end Silmaril.SSA.NominalResumptions
