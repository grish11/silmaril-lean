module

public import Silmaril.Semantics.PwT.DraftAssoc.Defs
public import Silmaril.Semantics.PwT.DraftSequence.Thms
import Silmaril.Proofs.Semantics.PwT.DraftAssoc

public section

namespace Silmaril.Semantics.PwT

variable {a : DraftRead} {P A B C AB BC : Model}

/-! ## A common order and a common dependency index -/

/-- Restrict the ambient order to the union. Shared labels and exact
operand orders follow from the two projections. -/
theorem DraftRead.buildOn_projects (pa : Projects P A) (pb : Projects P B)
    (wa : a.LawsOn A) (wb : a.LawsOn B) :
    a.SeqOn (DraftRead.buildOn A B P.dep (dep_irrefl P) (dep_trans P)) A B ∧
      Projects P (DraftRead.buildOn A B P.dep (dep_irrefl P) (dep_trans P)) :=
  Proofs.Semantics.PwT.DraftRead.buildOn_projects pa pb wa wb

/-- With both intermediates projected into the proposed result, S3
agrees everywhere on the carrier exactly under absorption. -/
theorem DraftRead.SeqOn.pre_assoc_iff (ab : a.SeqOn AB A B) (bc : a.SeqOn BC B C)
    (pl : Projects P AB) (pr : Projects P BC)
    (cover : ∀ e, e ∈ P.events ↔ e ∈ A.events ∨ e ∈ B.events ∨ e ∈ C.events) :
    (∀ e ∈ P.events, a.EquivOn (DraftRead.seqCondition P AB C e) (DraftRead.seqCondition P A BC e)) ↔
      a.Absorbs P A B C :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.pre_assoc_iff ab bc pl pr cover

/-! ## Changing the intermediate while preserving the exact outer model -/

theorem DraftRead.SeqOn.assoc_right_iff (ab : a.SeqOn AB A B) (l : a.SeqOn P AB C) :
    (∃ BC, a.SeqOn BC B C ∧ a.SeqOn P A BC) ↔ a.Absorbs P A B C :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.assoc_right_iff ab l

theorem DraftRead.SeqOn.assoc_left_iff (bc : a.SeqOn BC B C) (r : a.SeqOn P A BC) :
    (∃ AB, a.SeqOn AB A B ∧ a.SeqOn P AB C) ↔ a.Absorbs P A B C :=
  Proofs.Semantics.PwT.DraftRead.SeqOn.assoc_left_iff bc r

/-- Preservation of false at the full middle support suffices by
index monotonicity. There is no disjointness requirement. -/
theorem DraftRead.assoc_strict_middle (strict : a.EquivOn (B.transform B.support .ff) .ff) :
    (∃ AB, a.SeqOn AB A B ∧ a.SeqOn P AB C) ↔
      (∃ BC, a.SeqOn BC B C ∧ a.SeqOn P A BC) :=
  Proofs.Semantics.PwT.DraftRead.assoc_strict_middle strict

/-! ## Separate interpretation extending S3 to all names -/

/-- If A and B both preserve false at the empty index, the same
absorption test suffices for total S3. Strictness at the full
middle support is one way to obtain the last two hypotheses. -/
theorem DraftRead.assoc_total
    (emptyA : a.EquivOn (A.transform (fun _ => False) .ff) .ff)
    (emptyB : a.EquivOn (B.transform (fun _ => False) .ff) .ff)
    (absorb : a.Absorbs P A B C) :
    (∃ AB, a.SeqTotal AB A B ∧ a.SeqTotal P AB C) ↔
      (∃ BC, a.SeqTotal BC B C ∧ a.SeqTotal P A BC) :=
  Proofs.Semantics.PwT.DraftRead.assoc_total emptyA emptyB absorb

end Silmaril.Semantics.PwT
