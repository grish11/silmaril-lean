module

public import Silmaril.Cerberus.Bmc.PwTCell.Fulfillment.Defs
public import Silmaril.Cerberus.Bmc.PwTCell.Thms
public import Silmaril.Semantics.PwT.Fulfillment.Thms
import Silmaril.Proofs.Cerberus.Bmc.PwTCell.Fulfillment.Cell

public section

namespace Silmaril.Cerberus.Bmc.PwTCell

open Semantics.PwT

theorem initial_label (i v r : Byte) : (withInitial i v r).label 2 = initialStore i := rfl

theorem initial_dep (i v r : Byte) (d e : Event) :
    (withInitial i v r).dep d e ↔ (d = 2 ∧ (e = 0 ∨ e = 1)) ∨ (d = 0 ∧ e = 1) :=
  Proofs.Cerberus.Bmc.PwTCell.initial_dep i v r d e

theorem initial_projects (i v r : Byte) : Projects (withInitial i v r) (result v r) :=
  Proofs.Cerberus.Bmc.PwTCell.initial_projects i v r

theorem initial_complete (i v r : Byte) : (withInitial i v r).Complete :=
  Proofs.Cerberus.Bmc.PwTCell.initial_complete i v r

/-- The proposed named edge agrees with the raw witness on every vertex pair,
including the initial vertex and selectors that fail the base check. -/
theorem selected_rf (i v r : Byte) (k a b : Fin 3) :
    selected k (PreexecCat.actionId pre a) (PreexecCat.actionId pre b) ↔
      (candidate i v r k).witness.rf a b = true :=
  Proofs.Cerberus.Bmc.PwTCell.selected_rf i v r k a b

/-- The initial write is blocked even if it carries the same byte as the store. -/
theorem selected_iff (i v r : Byte) (k : Fin 3) :
    Fulfillment.Complete (withInitial i v r) (selected k) ↔ k = 1 ∧ r = v :=
  Proofs.Cerberus.Bmc.PwTCell.selected_iff i v r k

/-- Selector-by-selector comparison restricted to the fixed single-cell candidate. -/
theorem fulfilled_iff_accepted (i v r : Byte) (k : Fin 3) :
    Fulfillment.Complete (withInitial i v r) (selected k) ↔ verdict i v r k = some .accepted := by
  rw [selected_iff, accepted_iff]

/-- On the original denoted result, without the extra vertex. -/
theorem result_fulfilled_iff (v r : Byte) :
    (∃ rf, Fulfillment.Complete (result v r) rf) ↔ r = v :=
  Proofs.Cerberus.Bmc.PwTCell.result_fulfilled_iff v r

/-- For this fixed result only, adding fulfillment to observation suffices
for realization by the byte machine, ending at the stored value. -/
theorem fulfilled_observes_iff {O : Type*} (emit : Action → List O) (out : List O)
    (i v r : Byte) :
    ((∃ rf, Fulfillment.Complete (result v r) rf) ∧ Machine.PwTTrace.Observes (result v r) emit out) ↔
      Machine.PwTTrace.Realizes (result v r) memory id emit i out v := by
  simp only [result_fulfilled_iff, observes_result_iff, realizes_result_iff, true_and]

end Silmaril.Cerberus.Bmc.PwTCell
