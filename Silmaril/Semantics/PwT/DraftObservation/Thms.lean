module

public import Silmaril.Semantics.PwT.DraftObservation.Defs
public import Silmaril.Semantics.PwT.DraftFragment.Thms
public import Silmaril.Semantics.PwT.DraftAssoc.Thms
import Silmaril.Proofs.Semantics.PwT.DraftObservation

public section

namespace Silmaril.Semantics.PwT

variable {a : DraftRead} {α : ThreadId} {P Q A B C T : Model} {r s : Reg} {x y z : Loc} {i j m : Value}

/-! ## A read with a nonvacuous R4 premise -/

/-- When Q is false or the load labels agree, R4 tests exactly
one updated world at every dependency index. -/
theorem DraftRead.Reads.evaluates (rd : a.Reads α r x A) {w : World}
    (dom : a.InDomain w) (valid : ¬ w.q x ∨ A.Agrees w) :
    ∃ e ∈ A.events, a.InDomain (w.setReg r (w.ereg e)) ∧
      ∀ D p, (A.transform D p).Holds w ↔ p.Holds (w.setReg r (w.ereg e)) :=
  Proofs.Semantics.PwT.DraftRead.Reads.evaluates rd dom valid

theorem DraftRead.Bracketed.of_total (h : DraftRead.Bracketed a.SeqTotal P A B C) :
    DraftRead.Bracketed a.SeqOn P A B C :=
  Proofs.Semantics.PwT.DraftRead.Bracketed.of_total h

/-- Common read witnesses suffice. The suffix can be any lawful
operand. No agreement about order or disjointness is needed. -/
theorem DraftRead.Bracketed.pre_agree (ha : a.Reads α r x A) (hb : a.Reads α s y B)
    (l : DraftRead.Bracketed a.SeqOn P A B C) (t : DraftRead.Bracketed a.SeqOn Q A B C)
    {w : World} (dom : a.InDomain w) (va : ¬ w.q x ∨ A.Agrees w) (vb : ¬ w.q y ∨ B.Agrees w)
    (e : Event) : (P.pre e).Holds w ↔ (Q.pre e).Holds w :=
  Proofs.Semantics.PwT.DraftRead.Bracketed.pre_agree ha hb l t dom va vb e

/-- C3 fails for every choice of leaves, even with overlapping reads
of the same location. A trailing write cannot initialize them. -/
theorem DraftRead.Bracketed.incomplete (h : DraftRead.Bracketed a.SeqOn P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) (hc : a.Stores α z m C) :
    ¬ a.CompleteOn P :=
  Proofs.Semantics.PwT.DraftRead.Bracketed.incomplete h ha hb hc

/-- S2 makes agreement simultaneous even at shared names.
Both Q symbols can be true in the witnessing world. -/
theorem DraftRead.Bracketed.agree_exists (h : DraftRead.Bracketed a.SeqOn P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) :
    ∃ w, a.InDomain w ∧ w.q x ∧ w.q y ∧ A.Agrees w ∧ B.Agrees w :=
  Proofs.Semantics.PwT.DraftRead.Bracketed.agree_exists h ha hb

/-! ## Completeness after two singleton literal initializers -/

/-- C3 forces singleton read supports even if the trailing store has
arbitrary alternatives. One common label-agreeing valuation suffices. -/
theorem DraftRead.Bracketed.unique_reads (h : DraftRead.Bracketed a.SeqOn P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) (hc : a.Stores α z m C) (ne : x ≠ y)
    (init : a.Prefix α x y i j T P) (complete : a.CompleteOn T) :
    (∃! e, e ∈ A.events) ∧ (∃! e, e ∈ B.events) :=
  Proofs.Semantics.PwT.DraftRead.Bracketed.unique_reads h ha hb hc ne init complete

/-- For a complete literal-store leaf the name test is also
sufficient. C3 and C5 quantify over all worlds in the domain,
including worlds that disagree with either load label. -/
theorem DraftRead.Bracketed.initialized_iff (h : DraftRead.Bracketed a.SeqOn P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) (hc : a.Stores α z m C) (ne : x ≠ y)
    (init : a.Prefix α x y i j T P) (store : a.CompleteOn C) :
    a.CompleteOn T ↔ (∃! e, e ∈ A.events) ∧ (∃! e, e ∈ B.events) :=
  Proofs.Semantics.PwT.DraftRead.Bracketed.initialized_iff h ha hb hc ne init store

/-! ## Obstruction when S3 is extended to all names -/

/-- Set Q, let the location equal the unique load label, and give
its event register a different value. R4 then accepts false even
at the empty index. All-name S3 forbids this. -/
theorem DraftRead.Reads.not_total_singleton (rd : a.Reads α r x A) (one : ∃! e, e ∈ A.events) :
    ¬ a.SeqTotal P A B :=
  Proofs.Semantics.PwT.DraftRead.Reads.not_total_singleton rd one

/-- Even carrier-only prefix steps cannot give a complete result
if both steps inside the suffix require all-name S3. -/
theorem DraftRead.Bracketed.total_incomplete (h : DraftRead.Bracketed a.SeqTotal P A B C)
    (ha : a.Reads α r x A) (hb : a.Reads α s y B) (hc : a.Stores α z m C) (ne : x ≠ y)
    (init : a.Prefix α x y i j T P) : ¬ a.CompleteOn T :=
  Proofs.Semantics.PwT.DraftRead.Bracketed.total_incomplete h ha hb hc ne init

/-! ## Exact complete results after initialization under carrier S3 -/

/-- Both trees can realize the same complete T with the same leaf
models. The store need not be complete. The suffix may change. -/
theorem DraftRead.complete_prefix_assoc (ha : a.Reads α r x A) (hb : a.Reads α s y B)
    (hc : a.Stores α z m C) (ne : x ≠ y) (complete : a.CompleteOn T) :
    (∃ P L, a.Prefix α x y i j T P ∧ a.SeqOn L A B ∧ a.SeqOn P L C) ↔
      (∃ Q R, a.Prefix α x y i j T Q ∧ a.SeqOn R B C ∧ a.SeqOn Q A R) :=
  Proofs.Semantics.PwT.DraftRead.complete_prefix_assoc ha hb hc ne complete

/-- Pointwise equality of the complete initialized result sets of
the finite relaxed fragment. T itself, including its named pomset
and every logical field, is the observation on both sides. -/
theorem DraftRead.complete_read_read_store_assoc (ne : x ≠ y) (complete : a.CompleteOn T) :
    (∃ P, a.Prefix α x y i j T P ∧ DraftRead.seqSet a.SeqOn
      (DraftRead.seqSet a.SeqOn (a.Reads α r x) (a.Reads α s y)) (a.Stores α z m) P) ↔
    (∃ Q, a.Prefix α x y i j T Q ∧ DraftRead.seqSet a.SeqOn
      (a.Reads α r x) (DraftRead.seqSet a.SeqOn (a.Reads α s y) (a.Stores α z m)) Q) :=
  Proofs.Semantics.PwT.DraftRead.complete_read_read_store_assoc ne complete

end Silmaril.Semantics.PwT
