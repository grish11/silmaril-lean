module

public import Silmaril.Semantics.PwT.Fulfillment.Composition.Defs
public import Silmaril.Semantics.PwT.Fulfillment.Thms
public import Silmaril.Semantics.PwT.Sequence.Thms
import Silmaril.Proofs.Semantics.PwT.Fulfillment.Composition.Restriction
import Silmaril.Proofs.Semantics.PwT.Fulfillment.Composition.Gluing

public section

namespace Silmaril.Semantics.PwT.Fulfillment

variable {P A B : Model} {rf ra rb extra : RF} {d e : Event}

/-! ## Restricting an ambient relation -/

theorem respects_restrict (rf : RF) (A : Model) : Respects rf A (restrict A rf) :=
  fun _ _ => Iff.rfl

/-- Nested restrictions agree with direct restriction from the root. -/
theorem respects_via (sub : ∀ e ∈ B.events, e ∈ A.events)
    (h : Respects rf A ra) : Respects ra B rb ↔ Respects rf B rb :=
  Proofs.Semantics.PwT.Fulfillment.respects_via sub h

/-- M7b splits into the operand test and the additional blockers outside it. -/
theorem separated_iff (p : Projects P A) (pair : Inside A d e) :
    Separated P d e ↔ Separated A d e ∧ OutsideSeparated P A d e :=
  Proofs.Semantics.PwT.Fulfillment.separated_iff p pair

/-- Precisely when an operand source survives in the parent. -/
theorem source_iff (p : Projects P A) (pair : Inside A d e) :
    Source P d e ↔ Source A d e ∧ OutsideSeparated P A d e :=
  Proofs.Semantics.PwT.Fulfillment.source_iff p pair

/-- Injectivity, matching and separation descend without M7c or C7. -/
theorem common_respects (p : Projects P A) (h : Common P rf)
    (res : Respects rf A ra) : Common A ra :=
  Proofs.Semantics.PwT.Fulfillment.common_respects p h res

/-- All MCA1 edge conditions descend along an induced projection. -/
theorem m7_respects (p : Projects P A) (h : M7 P rf) (res : Respects rf A ra) : M7 A ra :=
  Proofs.Semantics.PwT.Fulfillment.m7_respects p h res

/-- Given parent coverage, operand coverage is equivalent to closure under
incoming RF. This needs injectivity but no M7c. -/
theorem covers_respects_iff (p : Projects P A) (h : Common P rf) (cover : Covers P rf)
    (res : Respects rf A ra) : Covers A ra ↔ SourceClosed A rf :=
  Proofs.Semantics.PwT.Fulfillment.covers_respects_iff p h cover res

/-- Operand completeness needs both its own logical completeness and
closure under incoming parent RF. -/
theorem complete_respects_iff (p : Projects P A) (h : Complete P rf)
    (res : Respects rf A ra) : Complete A ra ↔ A.Complete ∧ SourceClosed A rf :=
  Proofs.Semantics.PwT.Fulfillment.complete_respects_iff p h res

/-! ## Gluing two prescribed relations -/

/-- An edge on the overlap must be present in both operands or neither. -/
theorem respects_agree (h : RespectsBoth rf A B ra rb) : AgreeOnOverlap A B ra rb :=
  Proofs.Semantics.PwT.Fulfillment.respects_agree h

/-- Agreement on the overlap suffices for exact restriction of the glued
relation, independently of the extra cross edges. -/
theorem glue_respects (sa : ∀ {d e}, ra d e → Inside A d e)
    (sb : ∀ {d e}, rb d e → Inside B d e) (agree : AgreeOnOverlap A B ra rb) :
    RespectsBoth (glue A B ra rb extra) A B ra rb :=
  Proofs.Semantics.PwT.Fulfillment.glue_respects sa sb agree

/-- Every respecting relation on the union decomposes into the prescribed
edges and its own cross edges. A shared endpoint rules out the latter. -/
theorem respects_decompose (u : Union P A B) (support : ∀ {d e}, rf d e → Inside P d e)
    (h : RespectsBoth rf A B ra rb) (d e : Event) :
    rf d e ↔ glue A B ra rb rf d e :=
  Proofs.Semantics.PwT.Fulfillment.respects_decompose u support h d e

/-- A shared read can draw from either side, but its edge must already
occur on at least one side. No M7c assumption is needed. -/
theorem shared_target (u : Union P A B) (support : ∀ {d e}, rf d e → Inside P d e)
    (h : RespectsBoth rf A B ra rb) (ha : e ∈ A.events) (hb : e ∈ B.events) :
    rf d e ↔ ra d e ∨ rb d e := by
  rw [respects_decompose u support h d e]
  simp [glue, Cross, ha, hb]

/-- All MCA1 extensions on a fixed union. When compatible, the prescribed
union is the lower bound and adding all global cross sources is the upper
bound. Every intermediate relation works. -/
theorem m7_gluing_iff (u : Union P A B) (l : LabelUnion P A B) :
    (M7 P rf ∧ RespectsBoth rf A B ra rb) ↔
      Compatible P A B ra rb ∧
      (∀ d e, ra d e ∨ rb d e → rf d e) ∧
      (∀ d e, rf d e → glue A B ra rb (Source P) d e) :=
  Proofs.Semantics.PwT.Fulfillment.m7_gluing_iff u l

/-- An explicit greatest extension. Global source uniqueness prevents
conflicting choices, even at a coalesced read. -/
theorem greatest_gluing (u : Union P A B) (l : LabelUnion P A B) (h : Compatible P A B ra rb) :
    let rf := glue A B ra rb (Source P)
    M7 P rf ∧ RespectsBoth rf A B ra rb :=
  Proofs.Semantics.PwT.Fulfillment.greatest_gluing u l h

/-- Exact existence criterion, with no C7 premise on either operand. -/
theorem exists_complete_gluing_iff (u : Union P A B) (l : LabelUnion P A B) :
    (∃ rf, Complete P rf ∧ RespectsBoth rf A B ra rb) ↔
      P.Complete ∧ Compatible P A B ra rb ∧ Covers P (glue A B ra rb (Source P)) :=
  Proofs.Semantics.PwT.Fulfillment.exists_complete_gluing_iff u l

/-- With C7 on both sides, the union is the only possible extension.
Compatibility and parent logical completeness are still necessary. -/
theorem covered_gluing_iff (u : Union P A B) (l : LabelUnion P A B)
    (ca : Covers A ra) (cb : Covers B rb) :
    (Complete P rf ∧ RespectsBoth rf A B ra rb) ↔
      P.Complete ∧ Compatible P A B ra rb ∧ (∀ d e, rf d e ↔ ra d e ∨ rb d e) :=
  Proofs.Semantics.PwT.Fulfillment.covered_gluing_iff u l ca cb

/-! ## Nested composition -/

/-- Factor exact restrictions through the induced intermediate model Q.
The intermediate relation need not cover the reads of Q. -/
theorem factor_iff {Q : Model} (h : M7 P rf) (p : Projects P Q) (u : Union Q A B) :
    (∃ rq, M7 Q rq ∧ Respects rf Q rq ∧ RespectsBoth rq A B ra rb) ↔
      RespectsBoth rf A B ra rb :=
  Proofs.Semantics.PwT.Fulfillment.factor_iff h p u

/-- Lift Coq-profile rebracketing with M7 and S7, keeping the parent and
all three leaf relations fixed. This does not include the draft delay rule. -/
theorem seq_rebracket {C AB BC : Model} {rc : RF} (h : M7 P rf)
    (ab : Seq AB A B) (bc : Seq BC B C) (l : Projects P AB) (r : Projects P BC) :
    (Seq P AB C ∧ ∃ rab, M7 AB rab ∧ RespectsBoth rf AB C rab rc ∧ RespectsBoth rab A B ra rb) ↔
    (Seq P A BC ∧ ∃ rbc, M7 BC rbc ∧ RespectsBoth rf A BC ra rbc ∧ RespectsBoth rbc B C rb rc) :=
  Proofs.Semantics.PwT.Fulfillment.seq_rebracket h ab bc l r

end Silmaril.Semantics.PwT.Fulfillment
