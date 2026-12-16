module

public import Silmaril.SSA.PowersetFlowcharts.Defs
import Silmaril.Proofs.SSA.PowersetFlowcharts.Complete

/-! # C3 with freely varying actions

New results for Neel Krishnaswami's powerset calculus, §7.4.
Derivability is pointwise in the full predicate model. No instruction
equation, extensionality rule or uniqueness principle is needed.
-/

public section

namespace Silmaril.SSA.PowersetFlowcharts

open _root_.SSA AssertionPowerset PowersetComparison

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S} {Γ : Ctx S}
  {L : S.LTy} {P : S.CTy} {F : Set S.EOp} {t s : LTm S Γ L P}
  {W : C.Refine Γ P} {R : C.Refine Γ (.lab L)}

/-- Exactly when §6.2 (I2) allows the fault test. -/
theorem probe_valid_iff (C : Spec H S) (F : Set S.EOp) :
    (replace C (probe C F)).Valid ↔
      C.Valid ∧ ∀ f ∈ F, ∀ z i, (C.contract f z).pre i = ∅ :=
  Proofs.probe_valid_iff C F

/-- At a nonempty input, safety in the probe forces a single silent
outcome, independent of both the heap and the action interpretations.
The control rules derive the reduction at the given refinement. -/
theorem normalizes {γ : C.Env Γ} {x : C.Arg P} {U : Set H} {Q : Post H (C.Exit L)}
    (ht : Spec.uses t ⊆ F) (hu : U.Nonempty)
    (hv : Triple U (read C (probe C F) t γ x) Q) :
    ∃ o, (∀ a, read C a t γ x = quiet o) ∧
      C.EqDer C.noSchemas false true ⟨t, γ, x⟩ (normal C γ o) U Q :=
  Proofs.normalizes ht hu hv

/-- Test both triples and agreement in just one interpretation. -/
theorem universal_iff_probe (ht : Spec.uses t ⊆ F) (hs : Spec.uses s ⊆ F) :
    Universal C F t s W R ↔ ∀ γ x,
      Equal (W γ x) (read C (probe C F) t γ x) (read C (probe C F) s γ x) (R γ) :=
  Proofs.universal_iff_probe ht hs

/-- Free validity yields a control derivation whatever contracts are
available to the derivation. There is no common ghost sort hypothesis. -/
theorem universal_proves (ht : Spec.uses t ⊆ F) (hs : Spec.uses s ⊆ F)
    (h : Universal C F t s W R) : C.Proves C.noSchemas false t s W R :=
  Proofs.universal_proves ht hs h

/-- If contracts admit the probe, soundness gives the converse as well.
Only the effects occurring in either endpoint need to be free. -/
theorem complete (ht : Spec.uses t ⊆ F) (hs : Spec.uses s ⊆ F)
    (ok : (replace C (probe C F)).Valid) :
    C.Proves C.noSchemas false t s W R ↔ Universal C F t s W R :=
  Proofs.complete ht hs ok

/-- A loop that unconditionally takes the back edge may use any exit
controller, even one that would fault if called. -/
theorem unused_exits {E N M : S.LTy} (k : Lbl S Γ L E) (j : Lbl S Γ L N)
    (U : C.Refine Γ (.lab M)) :
    C.Proves C.noSchemas false (.fix k (.snd .stoup)) (.fix j (.snd .stoup)) U R :=
  Proofs.unused_exits k j U

end Silmaril.SSA.PowersetFlowcharts
