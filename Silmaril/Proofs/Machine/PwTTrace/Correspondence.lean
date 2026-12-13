module

public import Silmaril.Machine.PwTTrace.Defs
public import Silmaril.Semantics.PwT.Sequence.Thms
import Silmaril.Semantics.Pomset.Thms

public section

namespace Silmaril.Proofs.Machine.PwTTrace

open Silmaril.Machine Silmaril.Machine.PwTTrace Silmaril.Semantics.PwT

theorem schedule_iff (P : Model) (word : List Action) :
    Schedule P word ↔ P.core.IsLinearization word := by
  constructor
  · rintro ⟨f, labels, order⟩
    exact ⟨f.trans P.index, fun i => (label_on P _).symm.trans (labels i),
      fun i j h => order i j ((dep_on P _ _).mpr h)⟩
  · rintro ⟨f, labels, order⟩
    refine ⟨f.trans P.index.symm, ?_, ?_⟩
    · intro i
      rw [label_on, Equiv.trans_apply, Equiv.apply_symm_apply, labels]
    · intro i j h
      rw [dep_on, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] at h
      exact order i j h

/-- Numbering by position gives a chain exactly when it preserves and
reflects the whole order. The support list may contain duplicates. -/
theorem schedule_chain_iff (P : Model) (xs word : List Action)
    (support : ∀ e, e ∈ P.events ↔ e < xs.length)
    (labels : ∀ i : Fin xs.length, P.label i.val = xs.get i)
    (order : ∀ i j : Fin xs.length, P.dep i.val j.val ↔ i < j) :
    Schedule P word ↔ word = xs := by
  let names : Fin xs.length ≃ Occurrence P.events :=
    { toFun := fun i => ⟨i.val, (support _).mpr i.isLt⟩
      invFun := fun e => ⟨e.val, (support _).mp e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let iso : Semantics.Pomset.Iso (.ofList xs) P.core :=
    { toEquiv := names.trans P.index
      lt_iff := fun i j => (dep_on P (names i) (names j)).symm.trans (order i j)
      label_eq := fun i => (label_on P (names i)).symm.trans (labels i) }
  rw [schedule_iff]
  constructor
  · exact fun h => (h.of_iso iso.symm).eq_of_ofList
  · rintro rfl
    exact (Semantics.Pomset.isLinearization_ofList _).of_iso iso

theorem joint_iff (P : Model) :
    Joint P ↔ P.Consistent (P.termination.conj (.conjList (P.events.map P.pre))) := by
  simp [Joint, consistent_iff]

theorem joint_of_complete {P : Model} (h : P.Complete) : Joint P := by
  let w : World := ⟨fun _ => 0, fun _ => 0, fun e => (P.label e).val.getD 0, fun _ => false⟩
  refine ⟨w, ?_, h.term w, fun e he => h.pre e he w⟩
  intro e v hv
  obtain ⟨_, _, _, _, hl⟩ := (mem_theta P e v).mp hv
  simp [w, Action.val, hl]

variable {O S A : Type*} {P : Model} {M : Cslib.LTS S A} {label : A → Action}
  {emit : Action → List O} {s t : S} {out : List O}

theorem observes_of_equivalent {Q : Model} (h : P.Equivalent Q) (o : Observes P emit out) :
    Observes Q emit out := by
  obtain ⟨wf, ⟨w, agrees, term, pre⟩, xs, sched, proj⟩ := o
  obtain ⟨iso, _⟩ := equivalent_coreIso h
  refine ⟨(wf_equiv h).mp wf, ⟨w, ?_, (h.termination w).mp term, ?_⟩, xs, ?_, proj⟩
  · exact fun e v hv => agrees e v ((equivalent_theta h e v).mpr hv)
  · exact fun e he => (h.pre e w).mp (pre e ((h.events e).mpr he))
  · exact (schedule_iff Q xs).mpr (((schedule_iff P xs).mp sched).of_iso iso)

theorem realizes_sound (h : Realizes P M label emit s out t) :
    Observes P emit out ∧ Trace.Runs (projectedStep M label emit) s out t := by
  obtain ⟨wf, joint, actions, sched, path, rfl⟩ := h
  refine ⟨⟨wf, joint, actions.map label, sched, List.flatMap_map ..⟩, ?_⟩
  clear sched
  induction path with
  | refl => exact .refl _
  | stepL h _ ih =>
    rw [List.flatMap_cons]
    exact .cons ⟨_, h, rfl⟩ ih

end Silmaril.Proofs.Machine.PwTTrace
