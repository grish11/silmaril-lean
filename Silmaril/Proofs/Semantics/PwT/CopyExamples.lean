module

import Silmaril.Semantics.PwT.Copy.Thms

/-! The Leaky Semicolon §4.5, including limits of the one-read comparison. -/

namespace Silmaril.Semantics.PwT

private def copy (v u : Value) : Copy :=
  ⟨initThread, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, v, u⟩

-- The two events alone denote the program. Q prevents completeness, even with the edge.
example : Denotes initThread (copy 1 1).stmt ((copy 1 1).pair true) ∧
    ¬ ((copy 1 1).pair true).Complete :=
  ⟨Copy.pair_denotes (copy 1 1) true, Copy.bare_incomplete _ (Copy.pair_denotes (copy 1 1) true)⟩

-- For the independent case at Q = true, universal binding leaves exactly x = 1.
example (w : World) (q : w.q (copy 1 1).src = true) :
    (∀ z, (((copy 1 1).pair false).pre 2).Holds (w.setEReg 1 z)) ↔ w.loc (copy 1 1).src = 1 := by
  rw [Copy.bound_store_pre _ _ w q]
  simp [copy]

-- The draft's unequal-value exclusion needs the binding qualification.
example (b : Bool) : (((copy 0 1).pair b).pre 2).Satisfiable ∧
    ¬ ((copy 0 1).pair b).Consistent (((copy 0 1).pair b).pre 2) := by
  refine ⟨Copy.store_satisfiable _ _, ?_⟩
  rw [Copy.store_consistent_iff]
  decide

-- The matching prefix admits an entirely empty dependency relation.
example : ((copy 1 1).initialized 1 false).Complete ∧
    ∀ d e, ¬ ((copy 1 1).initialized 1 false).dep d e := by
  simp [Copy.initialized_complete_iff, Copy.initialized_dep, Copy.edge, copy]

-- A different initializer admits the copy with the edge.
example : ((copy 1 1).initialized 0 true).Complete ∧
    ((copy 1 1).initialized 0 true).dep 1 2 := by
  simp [Copy.initialized_complete_iff, Copy.initialized_dep, Copy.edge, copy]

-- No alternative complete derivation with this observation can omit the edge.
example (P : Model) (d e : Event) (h : Denotes initThread ((copy 1 1).prefixed 0) P)
    (full : P.Complete) (obs : (copy 1 1).Observes P d e) : P.dep d e :=
  (Copy.initialized_necessary (copy 1 1) 0 (by decide) h full obs).2.resolve_right (by decide)

-- Even the edge cannot repair a mismatched label.
example (i : Value) (b : Bool) :
    ¬ ∃ (P : Model) (d e : Event), Denotes (copy 0 1).thread ((copy 0 1).prefixed i) P ∧
      P.Complete ∧ (copy 0 1).Observes P d e ∧ (P.dep d e ↔ b = true) := by
  rw [Copy.possible_iff _ _ _ (by decide)]
  simp [copy]

-- With aliases, a write observation can pick the initializer itself.
-- Dropping the distinct-location premise would yield 1 = 0.
private def aliasCopy (u : Value) : Copy := { copy 1 u with dst := (copy 1 u).src }

example : ∃ P, Denotes initThread ((aliasCopy 0).prefixed 0) P ∧
    P.Complete ∧ (aliasCopy 0).Observes P 1 0 := by
  let c := aliasCopy 1
  let P := c.initialized 0 true
  have obs := Copy.initialized_observes c 0 true
  refine ⟨P, Copy.initialized_denotes c 0 true,
    (Copy.initialized_complete_iff c 0 true).mpr ⟨rfl, .inl rfl⟩, ?_⟩
  refine ⟨obs.readMem, List.mem_cons_self, obs.readLabel, ?_, obs.onlyRead⟩
  rw [(Copy.initialized_seq c 0 true).labels.left 0 List.mem_cons_self]
  simp [literalWrites, ofNamed_label, Copy.writeLabel, aliasCopy, copy, c]

end Silmaril.Semantics.PwT
