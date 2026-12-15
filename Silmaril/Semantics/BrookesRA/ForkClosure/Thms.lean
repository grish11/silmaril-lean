module

public import Silmaril.Semantics.BrookesRA.ForkClosure.Defs

import Silmaril.Proofs.Semantics.BrookesRA.ForkClosure.Basic

public section

namespace Silmaril.Semantics.BrookesRA.ForkClosure

variable {L V X Y : Type}

theorem alphabets_finite : Finite Bool ∧ Finite UInt8 :=
  Proofs.alphabets_finite

/-- The two input profiles have identical trace sets. Countability here is of
the entire set of frame/result pairs, even for an infinite result type. -/
theorem input_properties (P : Behavior Bool UInt8 .generating X) :
    traces (asNull P).accepts = traces P.accepts ∧ (traces P.accepts).Countable ∧
    (∀ t r, P.accepts t r → Valid t) ∧ saturate .generating P.accepts = P.accepts :=
  Proofs.input_properties P

/-- Both child views point down in both memories. -/
theorem memories :
    WellFormed strongMem ∧ down (xy 1 1) strongMem ∧ down (xy 2 0) strongMem ∧
    WellFormed weakMem ∧ down (xy 1 1) weakMem ∧ down (xy 2 0) weakMem :=
  Proofs.memories

/-- Loosening x@1 makes (1,0) downward, raising the greatest lower bound. -/
theorem infima :
    infAt strongMem (xy 1 1) (xy 2 0) (xy 0 0) ∧ infAt weakMem (xy 1 1) (xy 2 0) (xy 1 0) :=
  Proofs.infima

theorem frames : Valid (forkFrame strongMem) ∧ Valid (forkFrame weakMem) :=
  Proofs.frames

/-- One Loosen step changes the opening memory without changing either delimiter. -/
theorem loosens : Generating (forkFrame strongMem) (forkFrame weakMem) :=
  Proofs.loosens

/-- For fixed generating inputs, every null fork trace is a generating fork trace. -/
theorem null_subset (P : Behavior L V .generating X) (Q : Behavior L V .generating Y) :
    traces (parallel (asNull P) (asNull Q)).accepts ⊆ traces (parallel P Q).accepts :=
  Proofs.null_subset P Q

/-- On the same generating-closed inputs, taking the generating closure of
the null fork's output gives exactly the generating fork, for every frame and result. -/
theorem saturate_null_parallel (P : Behavior L V .generating X) (Q : Behavior L V .generating Y) :
    saturate .generating (parallel (asNull P) (asNull Q)).accepts = (parallel P Q).accepts :=
  Proofs.saturate_null_parallel P Q

/-- The null fork admits the starting trace but excludes its valid Loosen target.
The generating fork admits the target with the same result. -/
theorem separation (x : X) (y : Y) :
    (parallel (asNull (operand x)) (asNull (operand y))).accepts (forkFrame strongMem) (x, y) ∧
    (parallel (operand x) (operand y)).accepts (forkFrame weakMem) (x, y) ∧
    ¬ (parallel (asNull (operand x)) (asNull (operand y))).accepts (forkFrame weakMem) (x, y) :=
  Proofs.separation x y

/-- Strict inclusion on the very same input sets for any two inhabited result types.
In particular the two operands can be identical. -/
theorem strict_subset (x : X) (y : Y) :
    traces (parallel (asNull (operand x)) (asNull (operand y))).accepts ⊂
      traces (parallel (operand x) (operand y)).accepts :=
  Proofs.strict_subset x y

end Silmaril.Semantics.BrookesRA.ForkClosure
