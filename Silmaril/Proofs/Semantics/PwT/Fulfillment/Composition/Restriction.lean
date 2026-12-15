module

public import Silmaril.Semantics.PwT.Fulfillment.Composition.Defs
public import Silmaril.Semantics.PwT.Fulfillment.Thms

public section

namespace Silmaril.Proofs.Semantics.PwT.Fulfillment

open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Fulfillment

variable {P A B : Model} {rf ra rb : RF} {d e : Event}

theorem respects_via (sub : ∀ e ∈ B.events, e ∈ A.events)
    (h : Respects rf A ra) : Respects ra B rb ↔ Respects rf B rb := by
  have eqv (d e : Event) : restrict B ra d e ↔ restrict B rf d e := by
    rw [restrict, h, restrict, restrict]
    unfold Inside
    grind
  simp only [Respects, eqv]

theorem separated_iff (p : Projects P A) (pair : Inside A d e) :
    Separated P d e ↔ Separated A d e ∧ OutsideSeparated P A d e := by
  obtain ⟨hd, he⟩ := pair
  constructor
  · intro sep
    constructor
    · intro c hc block
      rw [← p.label c hc, ← p.label e he] at block
      rw [← p.order c hc d hd, ← p.order e he c hc]
      exact sep c (p.sub c hc) block
    · intro c hc out block
      rcases sep c hc block with (rfl | cd) | (rfl | ec)
      · exact (out hd).elim
      · exact .inl cd
      · exact (out he).elim
      · exact .inr ec
  · rintro ⟨sep, outside⟩ c hc block
    by_cases h : c ∈ A.events
    · rw [p.label c h, p.label e he] at block
      rw [p.order c h d hd, p.order e he c h]
      exact sep c h block
    · exact (outside c hc h block).imp Or.inr Or.inr

theorem source_iff (p : Projects P A) (pair : Inside A d e) :
    Source P d e ↔ Source A d e ∧ OutsideSeparated P A d e := by
  simp only [Source, External, p.label d pair.1, p.label e pair.2,
    p.order d pair.1 e pair.2, separated_iff p pair, and_assoc]

theorem common_respects (p : Projects P A) (h : Common P rf)
    (res : Respects rf A ra) : Common A ra := by
  have lift {d e} (de : ra d e) := (res d e).mp de
  constructor
  · exact fun de => (lift de).1
  · exact fun ce de => h.unique (lift ce).2 (lift de).2
  · intro d e de
    obtain ⟨⟨hd, he⟩, edge⟩ := lift de
    rw [← p.label d hd, ← p.label e he]
    exact h.matching edge
  · exact fun de => ((separated_iff p (lift de).1).mp (h.separated (lift de).2)).1

theorem m7_respects (p : Projects P A) (h : M7 P rf) (res : Respects rf A ra) : M7 A ra := by
  refine ⟨common_respects p h.toCommon res, ?_⟩
  intro d e de
  obtain ⟨⟨hd, he⟩, edge⟩ := (res d e).mp de
  exact (p.order d hd e he).mp (h.ordered edge)

theorem covers_respects_iff (p : Projects P A) (h : Common P rf) (cover : Covers P rf)
    (res : Respects rf A ra) : Covers A ra ↔ SourceClosed A rf := by
  constructor
  · intro ha d e de he
    have m := h.matching de
    simp only [Action.matchesRead, Action.blocks, Bool.and_eq_true, p.label e he] at m
    obtain ⟨c, ce⟩ := ha e he m.1.1.2
    obtain ⟨pair, edge⟩ := (res c e).mp ce
    exact h.unique edge de ▸ pair.1
  · intro closed e he read
    rw [← p.label e he] at read
    obtain ⟨d, de⟩ := cover e (p.sub e he) read
    exact ⟨d, (res d e).mpr ⟨⟨closed de he, he⟩, de⟩⟩

theorem complete_respects_iff (p : Projects P A) (h : Complete P rf)
    (res : Respects rf A ra) : Complete A ra ↔ A.Complete ∧ SourceClosed A rf := by
  have c := covers_respects_iff p h.edges.toCommon h.covers res
  exact ⟨fun a => ⟨a.model, c.mp a.covers⟩,
    fun a => ⟨a.1, m7_respects p h.edges res, c.mpr a.2⟩⟩

end Silmaril.Proofs.Semantics.PwT.Fulfillment
