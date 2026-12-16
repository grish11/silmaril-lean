module

public import Silmaril.SSA.HeapLocal.Outcomes.Defs

import Silmaril.Proofs.SSA.HeapLocal.Outcomes

public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {X Y : Family A H} {b : Bool}
  {B D : Finset A} {x y : X} {h : H} {o : Out A X}

theorem domain_eq (e : Res.mk B x = Res.mk D y) :
    domain A (X.fp x) \ B = domain A (X.fp y) \ D :=
  Proofs.domain_eq e

theorem success_iff : Outcome b X h (Out.ok B x) ↔ domain A (X.fp x) \ B ⊆ domain A h :=
  Proofs.success_iff

theorem failure_iff : Outcome b X h Out.fail ↔ b = true :=
  Proofs.failure_iff

theorem outcome_smul (π : FinPerm A) (ho : Outcome b X h o) :
    Outcome b X (π • h) (π • o) :=
  Proofs.outcome_smul π ho

theorem outcome_bind (ho : Outcome b X h o) {f : X → Out A Y}
    (he : ∀ (π : FinPerm A) x, π • f x = f (π • x))
    (hf : ∀ x, Outcome b Y (X.fp x) (f x)) : Outcome b Y h (Out.bind o f) :=
  Proofs.outcome_bind ho he hf

end Silmaril.SSA.HeapLocal
