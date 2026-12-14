module

public import Silmaril.Semantics.BrookesRA.Infimum.Defs
public import Silmaril.Semantics.BrookesRA.Infimum.Thms

import Silmaril.Proofs.Semantics.BrookesRA.Infimum.Examples

/-! Example 7.3 and the boundary of Proposition 6.7(2). -/

public section

namespace Silmaril.Semantics.BrookesRA

namespace Example73

theorem wellFormed : WellFormed memory :=
  Proofs.Example73.wellFormed

theorem children_down : down (xy 5 7) memory ∧ down (xy 7 5) memory :=
  Proofs.Example73.children_down

theorem infimum : infAt memory (xy 5 7) (xy 7 5) (xy 0 0) :=
  Proofs.Example73.infimum

/-- At x@5 the release view requires y@7, so (5,5) cannot point downward. -/
theorem min_not_down :
    (fun l => min (xy 5 7 l) (xy 7 5 l)) = xy 5 5 ∧ ¬ down (xy 5 5) memory :=
  Proofs.Example73.min_not_down

end Example73

namespace SingleLocation

/-- With only one location, a well-formed extension can insert an earlier
message. The opening memory then has no lower bound for these children. -/
theorem extension_without_infimum :
    WellFormed original ∧ WellFormed extended ∧ original ⊆ extended ∧
    down late.view original ∧ down early.view extended ∧
    ¬ ∃ c, infAt original late.view early.view c :=
  Proofs.SingleLocation.extension_without_infimum

/-- Two idle frames suffice. The earlier message enters in the environment gap. -/
theorem shuffle_without_infimum :
    ∃ (s t : Frame Unit UInt8) (w : Chronicle Unit UInt8),
      Valid s ∧ Valid t ∧ Brookes.Shuffle s.word t.word w ∧
      w.IsChain (fun p q => p.2 ⊆ q.1) ∧ ¬ ∃ c, infAt (opening w) s.first t.first c :=
  Proofs.SingleLocation.shuffle_without_infimum

end SingleLocation

end Silmaril.Semantics.BrookesRA
