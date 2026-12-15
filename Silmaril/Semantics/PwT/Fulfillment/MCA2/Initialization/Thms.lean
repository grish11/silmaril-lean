module

public import Silmaril.Semantics.PwT.Fulfillment.MCA2.Thms
public import Silmaril.Semantics.PwT.DraftInit.Thms
import Silmaril.Proofs.Semantics.PwT.Fulfillment.MCA2.Initialization.Rules

/-! # Reads-from for a fixed-location draft READ after literal initialization -/

public section

namespace Silmaril.Semantics.PwT.Fulfillment.MCA2

variable {a : DraftRead} {α : ThreadId} {h : Event} {i : Value} {B P : Model} {rf : RF}

/-- On this split every read must match the sole literal write and draw
from it. Logical completeness on the draft domain is separate. -/
theorem init_rf_iff (s : a.InitSeq α h i B P) :
    (Common P rf ∧ Covers P rf) ↔
      (∀ e ∈ B.events, a.value e = i) ∧ (∀ d e, rf d e ↔ d = h ∧ e ∈ B.events) :=
  Proofs.Semantics.PwT.Fulfillment.MCA2.init_rf_iff s

/-- S7 and S6a/b follow, even without an order from the write to the reads. -/
theorem init_local (s : a.InitSeq α h i B P) (com : Common P rf) (cov : Covers P rf) :
    RespectsBoth rf (a.initWrite α h i) B (fun _ _ => False) (fun _ _ => False) ∧
      SequenceOrder P (a.initWrite α h i) B rf :=
  Proofs.Semantics.PwT.Fulfillment.MCA2.init_local s com cov

/-- The exact additional order needed for MCA1 on the same result. -/
theorem init_m7_iff (s : a.InitSeq α h i B P) (com : Common P rf) (cov : Covers P rf) :
    M7 P rf ↔ ∀ e ∈ B.events, P.dep h e :=
  Proofs.Semantics.PwT.Fulfillment.MCA2.init_m7_iff s com cov

end Silmaril.Semantics.PwT.Fulfillment.MCA2
