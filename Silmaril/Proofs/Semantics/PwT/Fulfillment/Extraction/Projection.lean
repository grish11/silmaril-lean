module

public import Silmaril.Semantics.PwT.Fulfillment.Extraction.Defs
public import Silmaril.Semantics.Pomset.Thms
import Mathlib.Data.Set.Finite.Basic

public section

namespace Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction

open Silmaril.Semantics Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Fulfillment.Extraction

variable {a : DraftRead} {P : Model} (F : Presentation a P) {e : Event}

theorem phantom_simple (h : F.Phantom e) : Simple P F.merge e := by
  refine ⟨h.1, fun d hd eq => ?_⟩
  have idem := F.idem d hd
  rw [eq] at idem
  exact (h.2 idem).elim

theorem compound_real (h : F.Compound e) : F.Real e := by
  refine ⟨h.1, ?_⟩
  by_contra ne
  exact h.2 (phantom_simple F ⟨h.1, ne⟩)

theorem mem_names (test : Event → Bool) (cert : ∀ e ∈ P.events, test e = true ↔ Taut a (P.pre e)) :
    e ∈ F.names test ↔ F.Keep e := by
  simp only [Presentation.names, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Presentation.Keep, Simple]
  grind

theorem extract_induced :
    ∃ i : Pomset.Iso F.extract (P.core.induced (fun j => F.Keep (P.index.symm j).val)),
      ∀ e, (i.toEquiv e).val = P.index ⟨e.val, e.property.1.1⟩ := by
  let lift (e : F.extract.E) : Occurrence P.events := ⟨e.val, e.property.1.1⟩
  let f : F.extract.E ≃ {j : P.core.E // F.Keep (P.index.symm j).val} :=
    { toFun := fun e => ⟨P.index (lift e), by simpa [lift] using e.property⟩
      invFun := fun j => ⟨(P.index.symm j.val).val, j.property⟩
      left_inv := by intro e; apply Subtype.ext; simp [lift]
      right_inv := by intro j; apply Subtype.ext; simp [lift] }
  refine ⟨⟨f, ?_, ?_⟩, fun _ => rfl⟩
  · exact fun d e => (dep_on P (lift d) (lift e)).symm
  · exact fun e => (label_on P (lift e)).symm

theorem extract_finite : Finite F.extract.E := by
  have sub : {e | F.Keep e} ⊆ {e | e ∈ P.events} := fun _ h => h.1.1
  exact (P.events.finite_toSet.subset sub).to_subtype

private theorem path_iff (r : Event → Event → Prop)
    (trans : ∀ {d e f}, r d e → r e f → r d f) (d e : Event) :
    r d e ↔ Relation.TransGen r d e := by
  refine ⟨.single, fun path => ?_⟩
  induction path with
  | single h => exact h
  | tail _ last ih => exact trans ih last

theorem paths (d e : F.extract.E) :
    (F.extract.lt d e ↔ Relation.TransGen P.dep d.val e.val) ∧
    (F.program.lt d e ↔ Relation.TransGen F.po d.val e.val) :=
  ⟨path_iff P.dep (dep_trans P) _ _, path_iff F.po F.trans _ _⟩

theorem intervening_iff (d e : F.extract.E) :
    (∃ c, F.po d.val c ∧ F.po c e.val ∧ Taut a (P.pre c) ∧
      (P.label c).blocks (P.label e.val) = true) ↔
    (∃ c : F.extract.E, F.program.lt d c ∧ F.program.lt c e ∧
      (F.extract.label c).blocks (F.extract.label e) = true) := by
  constructor
  · rintro ⟨c, dc, ce, taut, block⟩
    exact ⟨⟨c, (F.simple dc).2, taut⟩, dc, ce, block⟩
  · rintro ⟨c, dc, ce, block⟩
    exact ⟨c.val, dc, ce, c.property.2, block⟩

theorem uniform_of_stable (h : F.Complete)
    (stable : ∀ c, F.Phantom c → Taut a (P.pre c) ∨ Taut a (P.pre c).neg) : F.Uniform := by
  let w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false⟩
  have dom : a.InDomain w := ⟨fun _ => a.zero, fun _ => a.zero, fun _ => a.zero⟩
  intro e comp
  obtain ⟨c, hc, eq, ne, enabled⟩ := F.m8b e comp.1 comp.2 w dom (h.1 e (compound_real F comp) w dom)
  have ph : F.Phantom c := ⟨hc, fun real => ne (real.symm.trans eq)⟩
  rcases stable c ph with taut | never
  · exact ⟨c, ph, eq, taut⟩
  · exact ((holds_neg ..).mp (never w dom) enabled).elim

theorem surjective_iff (h : F.Complete) : Function.Surjective F.origin ↔ F.Uniform := by
  constructor
  · intro onto e comp
    obtain ⟨c, hc⟩ := onto ⟨e, compound_real F comp⟩
    have eq : F.merge c.val = e := congrArg Subtype.val hc
    refine ⟨c.val, ⟨c.property.1.1, ?_⟩, eq, c.property.2⟩
    intro real
    exact comp.2 ((real.symm.trans eq) ▸ c.property.1)
  · intro unif e
    by_cases simple : Simple P F.merge e.val
    · exact ⟨⟨e.val, simple, h.1 _ e.property⟩, Subtype.ext e.property.2⟩
    · obtain ⟨c, ph, eq, taut⟩ := unif e.val ⟨e.property.1, simple⟩
      exact ⟨⟨c, phantom_simple F ph, taut⟩, Subtype.ext eq⟩

theorem origin_iso_iff (h : F.Complete) (pb : F.Pullback) :
    (∃ i : Pomset.Iso F.extract F.realCore, ∀ e, i.toEquiv e = F.origin e) ↔
      F.Uniform ∧ Function.Injective F.origin := by
  rw [← surjective_iff F h]
  constructor
  · rintro ⟨i, eq⟩
    have same : (i.toEquiv : F.extract.E → F.realCore.E) = F.origin := funext eq
    rw [← same]
    exact ⟨i.toEquiv.surjective, i.toEquiv.injective⟩
  · rintro ⟨onto, inj⟩
    let i : Pomset.Iso F.extract F.realCore :=
      { toEquiv := Equiv.ofBijective F.origin ⟨inj, onto⟩
        lt_iff := fun d e => (pb d.val d.property.1.1 e.val e.property.1.1).symm
        label_eq := fun e => (F.label e.val e.property.1.1).symm }
    exact ⟨i, fun _ => rfl⟩

end Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction
