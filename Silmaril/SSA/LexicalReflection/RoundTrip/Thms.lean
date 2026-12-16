module

public import Silmaril.SSA.LexicalReflection.RoundTrip.Defs
import Silmaril.SSA.LexicalComparison.Loops.Thms
import Silmaril.Proofs.SSA.LexicalReflection.RoundTrip

/-! Round trip through λ_lab and λ_iter for tagged lexical exits. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations LexicalComparison

variable {S : Sig} {Γ Δ K L : Ctx S} {A B : S.Ty} {ε : Eff}

theorem packed_paper {r : Rgn S Γ L} (h : IsPaper r) : IsPaper (packed r) :=
  Proofs.packed_paper h

theorem packed_congr {r s : Rgn S Γ L} (h : RegionEq r s) : RegionEq (packed r) (packed s) :=
  Proofs.packed_congr h

/-- Split off the head of a packed result. The tail still uses a single tag. -/
theorem packed_route (r : Rgn S Γ (A :: L)) (h : IsPaper r) :
    RegionEq (bindR (packed r) (route (Tag L) A)) (r.lsubst ((pack L .z).up [A])) :=
  Proofs.packed_route r h

/-- Quoting a unary region's decoded code returns the same tagged exit. -/
theorem quote_unary (r : Rgn S Γ L) (h : IsPaper r) (u : Unary r) :
    RegionEq (quote r.tr.D) (packed r) :=
  Proofs.quote_unary r h u

end SSA.LexicalReflection
