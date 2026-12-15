module

import Silmaril.Semantics.PwT.Builder.Thms
import Silmaril.Semantics.PwT.Examples.Thms

/-! Client checks distinguishing a proposal, its exact realization, and membership in Seq. -/

namespace Silmaril.Semantics.PwT

private def loads (e : Event) : Action :=
  if e = 0 then ⟨.fence .relaxed, initThread⟩ else ⟨.load false .relaxed ⟨1, by decide⟩ e, initThread⟩

-- Difference removes all copies of 1, keeps both copies of 2, and θ omits the fence.
example : (loadValues [1, 2, 0, 1, 2] loads).filter
    (fun ev => decide (ev ∉ loadValues [1] loads)) = [(2, 2), (2, 2)] := by
  rw [← theta_list_minus]
  decide

variable (α : ThreadId) (x : Loc)

private def shared (α : ThreadId) (x : Loc) (r : Event → Event → Prop) : SeqBuilder :=
  ⟨literalWrites [0] α x 1, literalWrites [0] α x 1, r⟩

-- Even a self-loop preserves all the logical guarantees of the source builder.
example : (shared α x Eq).Props ∧ (shared α x Eq).PartialWF ∧
    ¬ ∃ P, (shared α x Eq).Realizes P := by
  have wf := denotes_wf (literal_store 0 α x 1)
  have agree : (shared α x Eq).Agree := fun _ _ _ => rfl
  refine ⟨SeqBuilder.props _ wf wf agree, SeqBuilder.partial_wf _ wf wf agree, ?_⟩
  intro h
  exact ((SeqBuilder.realizable_iff _).mp h).irrefl 0 rfl

-- Strictness alone would silently discard the edge from 0 to the absent 1.
example : ¬ ∃ P, (shared α x Nat.lt).Realizes P := by
  intro h
  have ord := (SeqBuilder.realizable_iff _).mp h
  have he := (ord.supported (show 0 < 1 by decide)).2
  simp [SeqBuilder.events, shared, literalWrites, Model.ofNamed] at he

-- No transitive closure is inserted by exact realization.
example (q : SeqBuilder) (a : q.dep 0 1) (b : q.dep 1 2) (c : ¬ q.dep 0 2) :
    ¬ ∃ P, q.Realizes P :=
  fun h => c (((SeqBuilder.realizable_iff _).mp h).trans a b)

-- Realization of the empty relation retains the full list, including the shared name twice.
example : ∃ P, (shared α x (fun _ _ => False)).Realizes P ∧ P.events = [0, 0] := by
  let q := shared α x (fun _ _ => False)
  have h : q.IsOrder := ⟨fun _ h => h, fun h _ => h, fun h => False.elim h⟩
  exact ⟨q.realize h, SeqBuilder.realize_spec q h, rfl⟩

-- Dropping even one internal edge fails, including for a representable proposal.
example (q : SeqBuilder) (h : q.IsOrder) (a : q.left.WF) (b : q.right.WF)
    (lost : q.left.dep 0 1) (missing : ¬ q.dep 0 1) :
    ¬ Seq (q.realize h) q.left q.right := by
  intro seq
  have ok := (SeqBuilder.realize_seq_iff q h a b).mp seq
  obtain ⟨hd, he⟩ := dep_support _ lost
  exact missing ((ok.left 0 hd 1 he).mpr lost)

-- The source statement can have a result enumerating a merged write only once.
example : ∃ (q : SeqBuilder) (h : q.IsOrder), q.Compatible ∧
    (literalWrites [0] α x 1).Equivalent (q.realize h) := by
  obtain ⟨q, h, _, _, ok, eq⟩ :=
    (denotes_seq_iff_builder _ _ _ _).mp (repeated_store_coalesces 0 α x 1)
  exact ⟨q, h, ok, eq⟩

-- Congruence changes the operand and result independently.
example (A B P : Model) (wf : A.WF) (b : A.Equivalent B) (p : A.Equivalent P) :
    Seq P Model.init B :=
  (seq_more p (equivalent_refl Model.init) b).mp (seq_init_left wf)

-- A conflict on a shared name rules out compatibility for every relation.
example (r : Event → Event → Prop) :
    ¬ (SeqBuilder.t (literalWrites [0] α x 1) (literalWrites [0] α x 2) r).Compatible := by
  intro h
  have clash := h.agree 0 List.mem_cons_self List.mem_cons_self
  simp [literalWrites, ofNamed_label] at clash

end Silmaril.Semantics.PwT
