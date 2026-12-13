module

public import Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Defs
public import Silmaril.Semantics.PwT.Fulfillment.MCA2.Defs
import Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Replay

public section

namespace Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay

variable (a : DraftRead) (α : ThreadId) (m : Expr)

/-- Lemma 7.2 for a single IF with coalesced writes, with the exact
Def. 7.3 test for retention after fresh-name replay. -/
theorem reachable (input : m = .reg a.r ∨ m = .val 1) :
    ∃ F : Presentation a (extended a α m), Witness a α m F ∧ F.Complete ∧ F.Pullback ∧
      F.ThreadLocal ∧ F.Compound 0 ∧
      (∀ n, F.Keep n ↔ (n = 1 ∧ Taut a (test m)) ∨ (n = 2 ∧ Taut a (test m).neg)) :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.reachable a α m input

/-- The open statement refutes the uniform-witness conclusion of Lemma 7.4
even after Fig. 1 replay. Extraction loses the sole real write. -/
theorem free_register :
    ∃ F : Presentation a (extended a α (.reg a.r)), Witness a α (.reg a.r) F ∧
      F.Complete ∧ F.Pullback ∧ F.ThreadLocal ∧ F.Compound 0 ∧ (∀ n, ¬ F.Keep n) ∧
      ¬ F.Uniform ∧ ¬ Function.Surjective F.origin :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.free_register a α

/-- With a constant nonzero guard, the left copy represents the real write. -/
theorem constant_one :
    ∃ F : Presentation a (extended a α (.val 1)), Witness a α (.val 1) F ∧
      F.Complete ∧ F.Compound 0 ∧ (∀ n, F.Keep n ↔ n = 1) ∧ Function.Surjective F.origin :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.constant_one a α

/-- If Def. 5.1 I6a applies to IF, the unordered fresh split fails it. -/
theorem delay_iff (d e : Event) :
    MCA2.DelayOrder (branch a α m d e) (a.initWrite α d 1) (a.initWrite α e 1) ↔ d = e :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.delay_iff a α m d e

/-- Full action and ownership of every name in either IF result and the extension. -/
theorem result_label {es k n} (hn : n ∈ (result a α es k).events) :
    (result a α es k).label n = action a α :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.label a α hn

/-- On these store-only supports even the common RF clauses force empty RF. -/
theorem stores_rf (P : Model) (stores : ∀ n ∈ P.events, P.label n = action a α) :
    M7 P emptyRF ∧ Covers P emptyRF ∧ (∀ rf, Common P rf → rf = emptyRF) :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.stores_rf a α P stores

theorem empty_respects (A B : Model) : RespectsBoth emptyRF A B emptyRF emptyRF := by
  simp [RespectsBoth, Respects, restrict, emptyRF]

end Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay
