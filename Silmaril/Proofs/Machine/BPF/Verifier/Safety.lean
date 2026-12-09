module

public import Silmaril.Machine.BPF.Verifier.Defs

public section

namespace Silmaril.Proofs.Machine.BPF.Verifier
open Silmaril.Machine.BPF.Verifier

universe u v
variable {S : Type u} {A : Type v} [DecidableEq A] {sys : System S}
    {covers : A → S → Prop} {entry : A} {transfer : Transfer A} {cert : List A}

theorem checkCert_sound (model : Models sys covers entry transfer)
    (accepted : checkCert entry transfer cert = true) : Safe sys := by
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at accepted
  let inv := fun s => ∃ a ∈ cert, covers a s
  have closed : ∀ s, inv s → sys.good s ∧ ∀ t, sys.step s t → inv t := by
    rintro s ⟨a, ha, hs⟩
    have checked := accepted.2 a ha
    cases h : transfer a with
    | none => simp [closedAt, h] at checked
    | some bs =>
      simp only [closedAt, h, List.all_eq_true, decide_eq_true_eq] at checked
      obtain ⟨good, forward⟩ := model.localStep a s bs hs h
      refine ⟨good, fun t step => ?_⟩
      obtain ⟨b, hb, ht⟩ := forward t step
      exact ⟨b, checked b hb, ht⟩
  intro s reach
  have covered : inv s := by
    induction reach with
    | start h => exact ⟨entry, accepted.1, model.start _ h⟩
    | next _ step ih => exact (closed _ ih).2 _ step
  exact (closed _ covered).1

end Silmaril.Proofs.Machine.BPF.Verifier
