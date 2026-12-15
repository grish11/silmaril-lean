module

import Silmaril.Semantics.PwT.Fulfillment.Thms
import Silmaril.Semantics.PwT.Model.Thms

/-! The common result conditions alone can admit cyclic and ambiguous RF.
These structural examples make no statement-membership claim. -/

namespace Silmaril.Semantics.PwT.Fulfillment

private def x : Loc := ⟨1, by decide⟩
private def t : ThreadId := ⟨2, by decide⟩
private def put : Action := ⟨.store .plain .relaxed x 7, t⟩
private def get : Action := ⟨.load false .relaxed x 7, t⟩

/-- Two incomparable writes with identical labels. Name 0 occurs twice
in the list. The read is before both writes or after both. -/
private def fork (first : Bool) : Model :=
  let level := fun e : Event => if (e == 2) == first then 0 else 1
  Model.ofNamed [0, 1, 0, 2] (fun e => if e = 2 then get else put)
    (fun d e => level d < level e) (fun _ => Nat.lt_irrefl _) Nat.lt_trans
    (fun _ => .tt) (fun _ p => p) .tt

private theorem complete_fork (first : Bool) : (fork first).Complete := by
  refine ⟨?_, fun _ _ => holds_tt, holds_tt⟩
  exact ⟨⟨fun _ => pt_id, fun _ _ _ _ _ h => h⟩, fun _ _ h => h,
    fun _ _ _ _ _ _ => Iff.rfl, fun _ h => h, fun _ _ _ => Iff.rfl⟩

private def pick (w : Event) : RF := fun d e => d = w ∧ e = 2

private theorem backwards (c : Event) (h : c = 0 ∨ c = 1) : (fork true).dep 2 c := by
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide, Nat.zero_lt_one⟩

-- Each of two distinct RF choices covers the read and makes an RF/order cycle.
private theorem two_cyclic_choices (w : Event) (hw : w = 0 ∨ w = 1) :
    (fork true).Complete ∧ Common (fork true) (pick w) ∧ Covers (fork true) (pick w) ∧
    pick w w 2 ∧ (fork true).dep 2 w ∧ ¬ M7 (fork true) (pick w) := by
  have rev := backwards w hw
  have edge : pick w w 2 := ⟨rfl, rfl⟩
  refine ⟨complete_fork true, ?_, ?_, edge, rev, ?_⟩
  · constructor
    · rintro _ _ ⟨rfl, rfl⟩; exact (dep_support _ rev).symm
    · exact fun a b => a.1.trans b.1.symm
    · rintro _ _ ⟨rfl, rfl⟩; rcases hw with rfl | rfl <;> rfl
    · rintro _ _ ⟨rfl, rfl⟩ c hc _
      change c ∈ [0, 1, 0, 2] at hc
      by_cases h : c = 2
      · exact .inr (.inl h.symm)
      · exact .inr (.inr (backwards c (by simp at hc; grind)))
  · intro e he read
    change e ∈ [0, 1, 0, 2] at he
    simp at he
    rcases he with rfl | rfl | rfl | rfl <;> first | exact ⟨w, edge⟩ | exact Bool.noConfusion read
  · exact fun h => dep_irrefl _ _ (dep_trans _ rev (h.ordered edge))

-- Even ordering both matching writes before the read is insufficient.
-- Neither can meet M7b for the other.
private theorem incomparable_blockers : (fork false).Complete ∧ (fork false).dep 0 2 ∧ (fork false).dep 1 2 ∧
    ¬ ∃ rf, Complete (fork false) rf := by
  have a : (fork false).dep 0 2 := ⟨by decide, by decide, Nat.zero_lt_one⟩
  have b : (fork false).dep 1 2 := ⟨by decide, by decide, Nat.zero_lt_one⟩
  refine ⟨complete_fork false, a, b, ?_⟩
  rintro ⟨rf, h⟩
  obtain ⟨d, edge⟩ := h.covers 2 (by decide) rfl
  have hd := (h.edges.support edge).1
  change d ∈ [0, 1, 0, 2] at hd
  have sep := h.edges.separated edge
  have ne : d ≠ 2 := fun eq => dep_irrefl _ _ (eq ▸ h.edges.ordered edge)
  have w : d = 0 ∨ d = 1 := by simp at hd; grind
  rcases w with rfl | rfl
  · obtain ⟨_, _, lt⟩ := (blocker_before sep b rfl).resolve_left (by decide)
    exact Nat.lt_irrefl 0 lt
  · obtain ⟨_, _, lt⟩ := (blocker_before sep a rfl).resolve_left (by decide)
    exact Nat.lt_irrefl 0 lt

end Silmaril.Semantics.PwT.Fulfillment
