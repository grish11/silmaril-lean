module

public import Silmaril.Semantics.PwT.Fulfillment.Defs
public import Silmaril.Semantics.PwT.Model.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT.Fulfillment

open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Fulfillment

variable {P : Model} {rf : RF} {c d e : Event}

theorem blocker_before (h : Separated P d e) (ce : P.dep c e)
    (block : (P.label c).blocks (P.label e) = true) : c = d ∨ P.dep c d := by
  rcases h c (dep_support P ce).1 block with before | rfl | ec
  · exact before
  · exact (dep_irrefl P _ ce).elim
  · exact (dep_irrefl P _ (dep_trans P ce ec)).elim

theorem external_unique (hc : External P c e) (hd : External P d e)
    (cb : (P.label c).blocks (P.label e) = true)
    (db : (P.label d).blocks (P.label e) = true) : c = d := by
  rcases blocker_before hd.2 hc.1 cb with eq | cd
  · exact eq
  rcases blocker_before hc.2 hd.1 db with eq | dc
  · exact eq.symm
  · exact (dep_irrefl P _ (dep_trans P cd dc)).elim

theorem source_unique (hc : Source P c e) (hd : Source P d e) : c = d :=
  external_unique hc.2 hd.2 (Bool.and_eq_true_iff.mp hc.1).1 (Bool.and_eq_true_iff.mp hd.1).1

theorem m7_iff : M7 P rf ↔ ∀ d e, rf d e → Source P d e := by
  constructor
  · exact fun h _ _ de => ⟨h.matching de, h.ordered de, h.separated de⟩
  · intro h
    exact { support := fun de => dep_support P (h _ _ de).2.1
            unique := fun ce de => source_unique (h _ _ ce) (h _ _ de)
            matching := fun de => (h _ _ de).1
            separated := fun de => (h _ _ de).2.2
            ordered := fun de => (h _ _ de).2.1 }

theorem complete_iff :
    Complete P rf ↔ P.Complete ∧ Covers P (Source P) ∧ ∀ d e, rf d e ↔ Source P d e := by
  constructor
  · intro h
    have sub := m7_iff.mp h.edges
    refine ⟨h.model, ?_, fun d e => ⟨sub d e, ?_⟩⟩
    · intro e he read
      obtain ⟨c, ce⟩ := h.covers e he read
      exact ⟨c, sub _ _ ce⟩
    · intro de
      have read : (P.label e).isRead = true := by
        have matchLabel := de.1
        simp only [Action.matchesRead, Action.blocks, Bool.and_eq_true] at matchLabel
        exact matchLabel.1.1.2
      obtain ⟨c, ce⟩ := h.covers e (dep_support P de.2.1).2 read
      exact source_unique (sub c e ce) de ▸ ce
  · rintro ⟨hp, cover, eqv⟩
    refine ⟨hp, m7_iff.mpr (fun d e => (eqv d e).mp), ?_⟩
    intro e he read
    obtain ⟨d, de⟩ := cover e he read
    exact ⟨d, (eqv d e).mpr de⟩

theorem publication {a b : Event} (h : M7 P rf)
    (dc : P.dep d c) (ca : P.dep c a) (ab : rf a b) (be : P.dep b e)
    (block : (P.label c).blocks (P.label e) = true) : ¬ rf d e := by
  intro de
  have ce := dep_trans P ca (dep_trans P (h.ordered ab) be)
  rcases blocker_before (h.separated de) ce block with rfl | cd
  · exact dep_irrefl P _ dc
  · exact dep_irrefl P _ (dep_trans P dc cd)

end Silmaril.Proofs.Semantics.PwT.Fulfillment
