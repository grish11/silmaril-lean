module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Directed.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Directed.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.DirectedExample

/-! # Regression: ordered readback with two requests and a branch

`left := let x = lo() in case x of inl _ => lo() | inr _ => hi()` against
`right := let x = hi() in case x of inl _ => hi() | inr _ => hi()`, closed:
- `forward`: `left ⊑ right` natively;
- `forward_valid`: hence valid in the ordered strong Elgot class;
- `forward_of_valid`: and conversely, through Elgot conservativity at the
  (atomic) empty context;
- `backward_not` and `backward_not_valid`: `right ⊑ left` is neither derivable
  nor valid. The right program may leave `hi` pending at the empty log, and the
  left program never does.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.DirectedExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open Ordered.Directed (dirTheory)
open scoped LetSeq.StraightLine.Structural

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
local notation "Q" => Ordered.caseTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2))

theorem forward :
    Refinement false Γ₀ Q .nil
      (.let₁ (.op .lo .unit) (.case (.bv 0) (.op .lo .unit) (.op .hi .unit)))
      (.let₁ (.op .hi .unit) (.case (.bv 0) (.op .hi .unit) (.op .hi .unit))) C2 :=
  forward_proof

theorem forward_valid :
    OrderedLocallySmallValidity false (Ordered.embedTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2)))
      (Morphism.CaseIter.derivation dLeft) (Morphism.CaseIter.derivation dRight) :=
  (refinement_iff_valid_atomic atomic_nil dLeft dRight).1 forward

theorem forward_of_valid :
    Refinement false Γ₀ Q .nil
      (.let₁ (.op .lo .unit) (.case (.bv 0) (.op .lo .unit) (.op .hi .unit)))
      (.let₁ (.op .hi .unit) (.case (.bv 0) (.op .hi .unit) (.op .hi .unit))) C2 :=
  (refinement_iff_valid_atomic atomic_nil dLeft dRight).2 forward_valid

theorem backward_not :
    ¬ Refinement false Γ₀ Q .nil
      (.let₁ (.op .hi .unit) (.case (.bv 0) (.op .hi .unit) (.op .hi .unit)))
      (.let₁ (.op .lo .unit) (.case (.bv 0) (.op .lo .unit) (.op .hi .unit))) C2 :=
  backward_not_proof

theorem backward_not_valid :
    ¬ OrderedLocallySmallValidity false
      (Ordered.embedTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2)))
      (Morphism.CaseIter.derivation dRight) (Morphism.CaseIter.derivation dLeft) :=
  fun h => backward_not ((refinement_iff_valid_atomic atomic_nil dRight dLeft).2 h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.DirectedExample
