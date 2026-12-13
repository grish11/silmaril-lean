module

public import Silmaril.Semantics.PwT.Fulfillment.Composition.Defs
public import Silmaril.Semantics.PwT.Fulfillment.Thms
public import Silmaril.Semantics.PwT.Sequence.Thms
import Silmaril.Proofs.Semantics.PwT.Fulfillment.Composition.Restriction

public section

namespace Silmaril.Proofs.Semantics.PwT.Fulfillment

open Silmaril.Semantics.PwT Silmaril.Semantics.PwT.Fulfillment

variable {P A B : Model} {rf ra rb extra : RF}

theorem respects_agree (h : RespectsBoth rf A B ra rb) : AgreeOnOverlap A B ra rb := by
  intro d e ha hb
  rw [h.1 d e, h.2 d e]
  simp only [restrict, ha, hb, true_and]

theorem glue_respects (sa : ∀ {d e}, ra d e → Inside A d e)
    (sb : ∀ {d e}, rb d e → Inside B d e) (agree : AgreeOnOverlap A B ra rb) :
    RespectsBoth (glue A B ra rb extra) A B ra rb := by
  constructor <;> intro d e
  all_goals
    have a := @sa d e
    have b := @sb d e
    have eqv := agree d e
    simp only [restrict, glue, Inside, Cross] at *
    grind

theorem respects_decompose (u : Union P A B) (support : ∀ {d e}, rf d e → Inside P d e)
    (h : RespectsBoth rf A B ra rb) (d e : Event) :
    rf d e ↔ glue A B ra rb rf d e := by
  have s := @support d e
  simp only [Inside, u.events] at s
  rw [glue, h.1 d e, h.2 d e]
  unfold restrict Inside Cross
  grind

theorem m7_gluing_iff (u : Union P A B) (l : LabelUnion P A B) :
    (M7 P rf ∧ RespectsBoth rf A B ra rb) ↔
      Compatible P A B ra rb ∧
      (∀ d e, ra d e ∨ rb d e → rf d e) ∧
      (∀ d e, rf d e → glue A B ra rb (Source P) d e) := by
  have a := projects_left u l
  have b := projects_right u l
  constructor
  · rintro ⟨h, res⟩
    refine ⟨⟨m7_respects a h res.1, m7_respects b h res.2, respects_agree res, ?_, ?_⟩, ?_, ?_⟩
    · intro d e de
      obtain ⟨pair, edge⟩ := (res.1 d e).mp de
      exact ((separated_iff a pair).mp (h.separated edge)).2
    · intro d e de
      obtain ⟨pair, edge⟩ := (res.2 d e).mp de
      exact ((separated_iff b pair).mp (h.separated edge)).2
    · intro d e de
      exact de.elim (fun x => ((res.1 d e).mp x).2) (fun x => ((res.2 d e).mp x).2)
    · intro d e de
      rcases (respects_decompose u h.support res d e).mp de with x | x | ⟨cross, _⟩
      · exact .inl x
      · exact .inr (.inl x)
      · exact .inr (.inr ⟨cross, m7_iff.mp h d e de⟩)
  · rintro ⟨h, lower, upper⟩
    have res := glue_respects (extra := Source P) h.left.support h.right.support h.agree
    refine ⟨m7_iff.mpr ?_, ?_, ?_⟩
    · intro d e de
      rcases upper d e de with x | x | ⟨_, src⟩
      · exact (source_iff a (h.left.support x)).mpr ⟨m7_iff.mp h.left d e x, h.outsideLeft x⟩
      · exact (source_iff b (h.right.support x)).mpr ⟨m7_iff.mp h.right d e x, h.outsideRight x⟩
      · exact src
    · exact fun d e => ⟨fun x => ⟨h.left.support x, lower d e (.inl x)⟩,
        fun x => (res.1 d e).mpr ⟨x.1, upper d e x.2⟩⟩
    · exact fun d e => ⟨fun x => ⟨h.right.support x, lower d e (.inr x)⟩,
        fun x => (res.2 d e).mpr ⟨x.1, upper d e x.2⟩⟩

theorem greatest_gluing (u : Union P A B) (l : LabelUnion P A B) (h : Compatible P A B ra rb) :
    let rf := glue A B ra rb (Source P)
    M7 P rf ∧ RespectsBoth rf A B ra rb :=
  (m7_gluing_iff u l).mpr
    ⟨h, fun _ _ de => de.imp_right Or.inl, fun _ _ de => de⟩

theorem exists_complete_gluing_iff (u : Union P A B) (l : LabelUnion P A B) :
    (∃ rf, Complete P rf ∧ RespectsBoth rf A B ra rb) ↔
      P.Complete ∧ Compatible P A B ra rb ∧ Covers P (glue A B ra rb (Source P)) := by
  constructor
  · rintro ⟨rf, h, res⟩
    obtain ⟨compat, _, upper⟩ := (m7_gluing_iff u l).mp ⟨h.edges, res⟩
    refine ⟨h.model, compat, ?_⟩
    intro e he read
    obtain ⟨d, de⟩ := h.covers e he read
    exact ⟨d, upper d e de⟩
  · rintro ⟨hp, compat, cover⟩
    obtain ⟨edges, res⟩ := greatest_gluing u l compat
    exact ⟨_, ⟨hp, edges, cover⟩, res⟩

theorem covered_gluing_iff (u : Union P A B) (l : LabelUnion P A B)
    (ca : Covers A ra) (cb : Covers B rb) :
    (Complete P rf ∧ RespectsBoth rf A B ra rb) ↔
      P.Complete ∧ Compatible P A B ra rb ∧ (∀ d e, rf d e ↔ ra d e ∨ rb d e) := by
  have cover : Covers P (fun d e => ra d e ∨ rb d e) := by
    intro e he read
    rcases (u.events e).mp he with ha | hb
    · rw [l.left e ha] at read
      obtain ⟨d, de⟩ := ca e ha read
      exact ⟨d, .inl de⟩
    · rw [l.right e hb] at read
      obtain ⟨d, de⟩ := cb e hb read
      exact ⟨d, .inr de⟩
  constructor
  · rintro ⟨h, res⟩
    obtain ⟨compat, lower, _⟩ := (m7_gluing_iff u l).mp ⟨h.edges, res⟩
    refine ⟨h.model, compat, fun d e => ⟨?_, lower d e⟩⟩
    intro de
    have m := h.edges.matching de
    simp only [Action.matchesRead, Action.blocks, Bool.and_eq_true] at m
    obtain ⟨c, ce⟩ := cover e (h.edges.support de).2 m.1.1.2
    exact h.edges.unique (lower c e ce) de ▸ ce
  · rintro ⟨hp, compat, eqv⟩
    obtain ⟨edges, res⟩ := (m7_gluing_iff u l).mpr
      ⟨compat, fun d e => (eqv d e).mpr, fun d e de => ((eqv d e).mp de).imp_right Or.inl⟩
    refine ⟨⟨hp, edges, ?_⟩, res⟩
    intro e he read
    obtain ⟨d, de⟩ := cover e he read
    exact ⟨d, (eqv d e).mpr de⟩

theorem factor_iff {Q : Model} (h : M7 P rf) (p : Projects P Q) (u : Union Q A B) :
    (∃ rq, M7 Q rq ∧ Respects rf Q rq ∧ RespectsBoth rq A B ra rb) ↔
      RespectsBoth rf A B ra rb := by
  have via {rq} (res : Respects rf Q rq) : RespectsBoth rq A B ra rb ↔ RespectsBoth rf A B ra rb :=
    and_congr (respects_via (fun e he => (u.events e).mpr (.inl he)) res)
      (respects_via (fun e he => (u.events e).mpr (.inr he)) res)
  constructor
  · rintro ⟨_, _, res, both⟩
    exact (via res).mp both
  · intro both
    have res : Respects rf Q (restrict Q rf) := fun _ _ => Iff.rfl
    exact ⟨_, m7_respects p h res, res, (via res).mpr both⟩

theorem seq_rebracket {C AB BC : Model} {rc : RF} (h : M7 P rf)
    (ab : Seq AB A B) (bc : Seq BC B C) (l : Projects P AB) (r : Projects P BC) :
    (Seq P AB C ∧ ∃ rab, M7 AB rab ∧ RespectsBoth rf AB C rab rc ∧ RespectsBoth rab A B ra rb) ↔
    (Seq P A BC ∧ ∃ rbc, M7 BC rbc ∧ RespectsBoth rf A BC ra rbc ∧ RespectsBoth rbc B C rb rc) := by
  rw [rebracket ab bc l r]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨rab, m, ⟨res, c⟩, both⟩
    obtain ⟨a, b⟩ := (factor_iff h l ab.union).mp ⟨rab, m, res, both⟩
    obtain ⟨rbc, m', res', both'⟩ := (factor_iff h r bc.union).mpr ⟨b, c⟩
    exact ⟨rbc, m', ⟨a, res'⟩, both'⟩
  · rintro ⟨rbc, m, ⟨a, res⟩, both⟩
    obtain ⟨b, c⟩ := (factor_iff h r bc.union).mp ⟨rbc, m, res, both⟩
    obtain ⟨rab, m', res', both'⟩ := (factor_iff h l ab.union).mpr ⟨a, b⟩
    exact ⟨rab, m', ⟨res', c⟩, both'⟩

end Silmaril.Proofs.Semantics.PwT.Fulfillment
