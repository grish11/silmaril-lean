module

public import Silmaril.SSA.PowersetC1.Defs
import Silmaril.Proofs.SSA.PowersetC1.Separation

/-! # Exact framed triples versus the control rules in powerset C1 -/

public section

namespace Silmaril.SSA.PowersetC1

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory
universe u

/-- The frame is the same in both triples. Cancellation identifies the
two witnesses for the part returned by the computation. -/
theorem triple_inter {H X : Type u} [SepAlg H] {U : Set H} {k : Beh H X} {P Q : Post H X}
    (p : Triple U k P) (q : Triple U k Q) : Triple U k (fun x => P x ∩ Q x) :=
  Proofs.triple_inter p q

variable (D : Data) [DecidableEq D.Loc] (c : Call D)

/-- A total, deterministic implementation witnesses consistency. -/
theorem valid_left : (spec D (fun _ => ret (.inl ()))).Valid :=
  Proofs.valid_left D

/-- Each jump is typed with the left ghost, independently of the implementation. -/
theorem typed :
    (spec D c).Typed (forward D) (fun _ _ => {emp}) (fun _ _ => {emp}) ∧
    (spec D c).Typed (constant D) (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  Proofs.typed D c

/-- Returning is optional. Every return is left and preserves the frame. -/
theorem only_left (ok : (spec D c).Valid) (a : Input D) :
    Triple {emp} (c a) (fun b => {h | b = .inl () ∧ h = emp}) :=
  Proofs.only_left D c ok a

/-- Validity in every §6 implementation of the signature. -/
theorem equivalent (ok : (spec D c).Valid) :
    (spec D c).Equivalent (forward D) (constant D) (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  Proofs.equivalent D c ok

/-- Failure already at one fixed argument and any exit refinement. -/
theorem not_at (a : Input D) {U : Set D.State} (hu : emp ∈ U)
    {Q : Post D.State Bit} {fr : Bool} {G : (spec D c).Schemas}
    (hg : ∀ {L} (p q : (spec D c).Point L) F, G p q F → uniform D c p q F) :
    ¬ (spec D c).EqDer G false fr
      ⟨forward D, ((), a), .unit⟩ ⟨constant D, ((), a), .unit⟩ U Q :=
  Proofs.not_at D c a hu hg

/-- No proof even with pointwise specialization, arbitrary covers,
effectful simulation and all uniformly valid heap equations. -/
theorem not_proves (a : Input D) {G : (spec D c).Schemas}
    (hg : ∀ {L} (p q : (spec D c).Point L) F, G p q F → uniform D c p q F) :
    ¬ (spec D c).Proves G false (forward D) (constant D) (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  fun h => not_at D c a (U := {emp}) rfl hg (h ((), a) .unit)

end Silmaril.SSA.PowersetC1
