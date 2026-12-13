module

public import Silmaril.Semantics.PwT.DraftFragment.Defs
public import Silmaril.Semantics.PwT.DraftInit.Thms
import Silmaril.Proofs.Semantics.PwT.DraftFragment

public section

namespace Silmaril.Semantics.PwT

variable {a : DraftRead} {α : ThreadId} {P A B : Model} {r s : Reg} {x y z : Loc} {i : Value}

/-! ## Relaxed leaf witnesses -/

theorem DraftRead.initWrite_stores (a : DraftRead) (α : ThreadId) (h : Event) (i : Value)
    (hi : i ∈ a.values) : a.Stores α a.x i (a.initWrite α h i) :=
  Proofs.Semantics.PwT.DraftRead.initWrite_stores a α h i hi

/-- R3 and R4 when Q is false. Even with no active guard the
fallback tests a nonempty value domain. X2 is unnecessary. -/
theorem DraftRead.Clauses.no_q (rd : a.Clauses α A) {w : World} (dom : a.InDomain w) (off : ¬ w.q a.x) :
    (∀ e, ¬ (A.pre e).Holds w) ∧ (∀ D, ¬ (A.transform D .ff).Holds w) :=
  Proofs.Semantics.PwT.DraftRead.Clauses.no_q rd dom off

/-- At an event absent from the suffix, the result precondition
entails Qx for every possible first READ witness. -/
theorem DraftRead.SeqOn.read_only_pre (seq : a.SeqOn P A B) (rd : a.Reads α r x A)
    {e : Event} (he : e ∈ P.events) (no : e ∉ B.events) {w : World} (dom : a.InDomain w) :
    (P.pre e).Holds w → w.q x :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.read_only_pre seq rd he no dom

/-! ## Observable restriction on every right-associated result -/

/-- For distinct read locations the final load labels determine
exactly the names in the first leaf, disjoint from the suffix.
The store may be at either read location. -/
theorem DraftRead.SeqOn.first_read_names (seq : a.SeqOn P A B) (rd : a.Reads α r x A)
    (suffix : DraftRead.seqSet a.SeqOn (a.Reads α s y) (a.Stores α z i) B) (ne : x ≠ y) (e : Event) :
    (e ∈ A.events ↔ e ∈ P.events ∧ ∃ v, P.label e = ⟨.load false .relaxed x v, α⟩) ∧
      (e ∈ A.events → e ∉ B.events) :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.first_read_names seq rd suffix ne e

/-- This test uses only the proposed result. It quantifies over all
leaf models and intermediate witnesses, without assuming completeness. -/
theorem DraftRead.read_read_store_pre (ne : x ≠ y)
    (right : DraftRead.seqSet a.SeqOn (a.Reads α r x)
      (DraftRead.seqSet a.SeqOn (a.Reads α s y) (a.Stores α z i)) P)
    {e : Event} {v : Value} (he : e ∈ P.events) (label : P.label e = ⟨.load false .relaxed x v, α⟩)
    {w : World} (dom : a.InDomain w) : (P.pre e).Holds w → w.q x :=
  Proofs.Semantics.PwT.DraftRead.read_read_store_pre ne right he label dom

/-- A total left-associated witness violating the observable test
separates both choices of binary semantics. The leaves range over
the same relaxed statement sets on each side. -/
theorem DraftRead.read_read_store_separates (ne : x ≠ y)
    (left : DraftRead.seqSet a.SeqTotal
      (DraftRead.seqSet a.SeqTotal (a.Reads α r x) (a.Reads α s y)) (a.Stores α z i) P)
    {e : Event} {v : Value} (he : e ∈ P.events) (label : P.label e = ⟨.load false .relaxed x v, α⟩)
    {w : World} (dom : a.InDomain w) (pre : (P.pre e).Holds w) (off : ¬ w.q x) :
    ∀ seq ∈ [a.SeqOn, a.SeqTotal],
      DraftRead.seqSet seq (DraftRead.seqSet seq (a.Reads α r x) (a.Reads α s y)) (a.Stores α z i) P ∧
        ¬ DraftRead.seqSet seq (a.Reads α r x) (DraftRead.seqSet seq (a.Reads α s y) (a.Stores α z i)) P :=
  Proofs.Semantics.PwT.DraftRead.read_read_store_separates ne left he label dom pre off

end Silmaril.Semantics.PwT
