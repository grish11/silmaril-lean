module

public import Silmaril.Semantics.PwT.Fulfillment.Defs
import Silmaril.Proofs.Semantics.PwT.Fulfillment.Source

public section

namespace Silmaril.Semantics.PwT.Fulfillment

variable {P : Model} {rf : RF} {c d e : Event}

/-- Every blocker strictly before the read is at or before the source,
even without M7c. -/
theorem blocker_before (h : Separated P d e) (ce : P.dep c e)
    (block : (P.label c).blocks (P.label e) = true) : c = d ∨ P.dep c d :=
  Proofs.Semantics.PwT.Fulfillment.blocker_before h ce block

/-- The order determines at most one external blocker even before checking values. -/
theorem external_unique (hc : External P c e) (hd : External P d e)
    (cb : (P.label c).blocks (P.label e) = true)
    (db : (P.label d).blocks (P.label e) = true) : c = d :=
  Proofs.Semantics.PwT.Fulfillment.external_unique hc hd cb db

/-- M7a–c already force injectivity, even across different proposals. -/
theorem source_unique (hc : Source P c e) (hd : Source P d e) : c = d :=
  Proofs.Semantics.PwT.Fulfillment.source_unique hc hd

/-- Every subrelation of the canonical source relation satisfies M7. -/
theorem m7_iff : M7 P rf ↔ ∀ d e, rf d e → Source P d e :=
  Proofs.Semantics.PwT.Fulfillment.m7_iff

/-- With C7 the entire relation is forced, including the absence of
off-support edges and edges into nonreads. -/
theorem complete_iff :
    Complete P rf ↔ P.Complete ∧ Covers P (Source P) ∧ ∀ d e, rf d e ↔ Source P d e :=
  Proofs.Semantics.PwT.Fulfillment.complete_iff

theorem exists_complete_iff :
    (∃ rf, Complete P rf) ↔ P.Complete ∧ Covers P (Source P) := by
  constructor
  · rintro ⟨rf, h⟩; exact ⟨h.model, (complete_iff.mp h).2.1⟩
  · exact fun h => ⟨Source P, complete_iff.mpr ⟨h.1, h.2, fun _ _ => Iff.rfl⟩⟩

theorem source_equiv {Q : Model} (h : P.Equivalent Q) :
    Source P d e ↔ Source Q d e := by
  simp only [Source, External, Separated, h.events, h.label, h.dep]

/-- Draft §5.1 (pub). Following publication via a → b, the read e
cannot use d across an intervening blocker c. The three intra-thread
orders are hypotheses, independent of the Coq delay tests. -/
theorem publication {a b : Event} (h : M7 P rf)
    (dc : P.dep d c) (ca : P.dep c a) (ab : rf a b) (be : P.dep b e)
    (block : (P.label c).blocks (P.label e) = true) : ¬ rf d e :=
  Proofs.Semantics.PwT.Fulfillment.publication h dc ca ab be block

end Silmaril.Semantics.PwT.Fulfillment
