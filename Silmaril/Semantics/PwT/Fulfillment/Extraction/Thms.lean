module

public import Silmaril.Semantics.PwT.Fulfillment.Extraction.Defs
public import Silmaril.Semantics.Pomset.Thms
import Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Projection

public section

namespace Silmaril.Semantics.PwT.Fulfillment.Extraction.Presentation

variable {a : DraftRead} {P : Model} (F : Presentation a P) {e : Event}

theorem phantom_simple (h : F.Phantom e) : Simple P F.merge e :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.phantom_simple F h

theorem compound_real (h : F.Compound e) : F.Real e :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.compound_real F h

theorem phantom_origin (h : F.Phantom e) : F.Compound (F.merge e) :=
  ⟨F.supported e h.1, fun simple => h.2 (simple.2 e h.1 rfl).symm⟩

/-- A certified test enumerates exactly the candidate names in Def. 7.3. -/
theorem mem_names (test : Event → Bool) (cert : ∀ e ∈ P.events, test e = true ↔ Taut a (P.pre e)) :
    e ∈ F.names test ↔ F.Keep e :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.mem_names F test cert

/-- The extracted dependency pomset is the induced subpomset on
exactly the retained names, via the original name bijection. -/
theorem extract_induced :
    ∃ i : Pomset.Iso F.extract (P.core.induced (fun j => F.Keep (P.index.symm j).val)),
      ∀ e, (i.toEquiv e).val = P.index ⟨e.val, e.property.1.1⟩ :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.extract_induced F

theorem extract_finite : Finite F.extract.E :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.extract_finite F

/-- Paths may pass through deleted names. Each order is restricted separately. -/
theorem paths (d e : F.extract.E) :
    (F.extract.lt d e ↔ Relation.TransGen P.dep d.val e.val) ∧
    (F.program.lt d e ↔ Relation.TransGen F.po d.val e.val) :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.paths F d e

theorem origin_label (e : F.extract.E) : F.extract.label e = F.realCore.label (F.origin e) :=
  F.label e.val e.property.1.1

theorem origin_lt (pb : F.Pullback) (d e : F.extract.E) :
    F.extract.lt d e ↔ F.realCore.lt (F.origin d) (F.origin e) :=
  pb d.val d.property.1.1 e.val e.property.1.1

theorem program_thread (locality : F.ThreadLocal) {d e : F.extract.E} (h : F.program.lt d e) :
    (F.realCore.label (F.origin d)).thread = (F.realCore.label (F.origin e)).thread := by
  rw [← F.origin_label, ← F.origin_label]
  exact locality h

/-- The intervening-blocker test in Lemma 5.3 for already retained endpoints.
M9 ensures that a tautological intermediate name is itself retained. -/
theorem intervening_iff (d e : F.extract.E) :
    (∃ c, F.po d.val c ∧ F.po c e.val ∧ Taut a (P.pre c) ∧
      (P.label c).blocks (P.label e.val) = true) ↔
    (∃ c : F.extract.E, F.program.lt d c ∧ F.program.lt c e ∧
      (F.extract.label c).blocks (F.extract.label e) = true) :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.intervening_iff F d e

/-- One sufficient fragment for Lemma 7.4. Each phantom precondition
has a world-independent truth value on the domain. -/
theorem uniform_of_stable (h : F.Complete)
    (stable : ∀ c, F.Phantom c → Taut a (P.pre c) ∨ Taut a (P.pre c).neg) : F.Uniform :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.uniform_of_stable F h stable

/-- Real-name coverage needs a single tautological phantom for each
compound event. M8b alone gives a potentially different witness per world. -/
theorem surjective_iff (h : F.Complete) : Function.Surjective F.origin ↔ F.Uniform :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.surjective_iff F h

/-- Exact criterion for provenance to give a dependency-pomset isomorphism. -/
theorem origin_iso_iff (h : F.Complete) (pb : F.Pullback) :
    (∃ i : Pomset.Iso F.extract F.realCore, ∀ e, i.toEquiv e = F.origin e) ↔
      F.Uniform ∧ Function.Injective F.origin :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.origin_iso_iff F h pb

theorem linearization_iff (h : F.Complete) (pb : F.Pullback)
    (unif : F.Uniform) (inj : Function.Injective F.origin) (word : List Action) :
    F.extract.IsLinearization word ↔ F.realCore.IsLinearization word := by
  obtain ⟨i, _⟩ := (F.origin_iso_iff h pb).mpr ⟨unif, inj⟩
  exact ⟨fun lin => lin.of_iso i, fun lin => lin.of_iso i.symm⟩

/-- Equality of the outputs of full dependency linearizations, including
silent projections. No machine realization or joint logical judgment. -/
theorem outputs_iff {O : Type*} (h : F.Complete) (pb : F.Pullback)
    (unif : F.Uniform) (inj : Function.Injective F.origin) (emit : Action → List O) (out : List O) :
    (∃ word, F.extract.IsLinearization word ∧ word.flatMap emit = out) ↔
    (∃ word, F.realCore.IsLinearization word ∧ word.flatMap emit = out) := by
  simp only [F.linearization_iff h pb unif inj]

end Silmaril.Semantics.PwT.Fulfillment.Extraction.Presentation
