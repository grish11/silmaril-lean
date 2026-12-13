module

public import Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.Defs
public import Silmaril.Semantics.PwT.Fulfillment.Extraction.Thms
import Silmaril.Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned

public section

namespace Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned

variable {a : DraftRead} {α : ThreadId} {v : Value} {F : Presentation a (extended a α v)}

/-- A valid literal assignment can prefix any lawful draft result. -/
theorem prepend_seq {B : Model} (hv : v ∈ a.values) (hb : a.LawsOn B) :
    a.SeqOn (prepend a v B) (assignment a v) B :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.prepend_seq hv hb

/-- Derive both sequences and the complete Lemma 7.2 extension. -/
theorem reachable (α : ThreadId) (hv : v ∈ a.values) :
    ∃ F : Presentation a (extended a α v), Witness a α v F :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.reachable α hv

/-- S3 and I3 force the same choice in every world, for any result
derived with the two singleton leaves, even if their names coincide. -/
theorem Derives.holds_pre {d e : Event} {P : Model} (h : Derives a α (program a v) d e P)
    (n : Event) {w : World} (hw : a.InDomain w) :
    (P.pre n).Holds w ↔ n = if v = 0 then e else d :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.holds_pre h n hw

/-- Def. 7.3 keeps exactly 2 for zero and exactly 1 for nonzero. -/
theorem Witness.keep_iff (h : Witness a α v F) (n : Event) : F.Keep n ↔ n = selected v :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.keep_iff h n

theorem Witness.bijective (h : Witness a α v F) : Function.Bijective F.origin :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.bijective h

/-- The conclusion of Lemma 7.4 for this literal-initialized replay. -/
theorem Witness.uniform (h : Witness a α v F) : F.Uniform :=
  (F.surjective_iff h.complete).mp h.bijective.2

theorem original_word (a : DraftRead) (α : ThreadId) (v : Value) (word : List Action) :
    (branch a α v 0 0).core.IsLinearization word ↔ word = [action a α] :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.original_word a α v word

/-- By Presentation.outputs_iff the only extracted output is the
projection of the merged write, including when that projection is silent. -/
theorem Witness.outputs {O : Type*} (h : Witness a α v F) (emit : Action → List O) (out : List O) :
    (∃ word, F.extract.IsLinearization word ∧ word.flatMap emit = out) ↔ out = emit (action a α) :=
  Proofs.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned.outputs h emit out

theorem Witness.outputs_iff {O : Type*} (h : Witness a α v F) (emit : Action → List O) (out : List O) :
    (∃ word, F.extract.IsLinearization word ∧ word.flatMap emit = out) ↔
    (∃ word, (branch a α v 0 0).core.IsLinearization word ∧ word.flatMap emit = out) := by
  rw [h.outputs]
  simp [original_word, eq_comm]

end Silmaril.Semantics.PwT.Fulfillment.Extraction.Replay.Assigned
