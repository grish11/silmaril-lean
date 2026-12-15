module

import Silmaril.Semantics.PwT.Fulfillment.Composition.Thms

/-! Complete model examples with identity transformers. We check the PAR
judgment, without claiming that the operands denote primitive statements. -/

namespace Silmaril.Semantics.PwT.Fulfillment

private def x : Loc := ⟨1, by decide⟩
private def t : ThreadId := ⟨2, by decide⟩

private def act (e : Event) : Action :=
  if e = 2 then ⟨.load false .relaxed x 7, t⟩ else ⟨.store .plain .relaxed x 7, t⟩

private def chain (es : List Event) : Model :=
  Model.ofNamed es act Nat.lt Nat.lt_irrefl Nat.lt_trans (fun _ => .tt) (fun _ p => p) .tt

private theorem chain_complete (es : List Event) : (chain es).Complete := by
  refine ⟨?_, fun _ _ => holds_tt, holds_tt⟩
  exact ⟨⟨fun _ => pt_id, fun _ _ _ _ _ h => h⟩, fun _ _ h => h,
    fun _ _ _ _ _ _ => Iff.rfl, fun _ h => h, fun _ _ _ => Iff.rfl⟩

private def A := chain [0, 2]
private def B := chain [1]
private def P := chain [0, 1, 2]
private def pick (w : Event) : RF := fun d e => d = w ∧ e = 2
private def empty : RF := fun _ _ => False

private theorem par : Par P A B := by
  have hp := chain_complete [0, 1, 2]
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ => Iff.rfl, ?_, hp.wf, (chain_complete [0, 2]).wf⟩
  · constructor
    · intro e
      change e ∈ [0, 1, 2] ↔ e ∈ [0, 2] ∨ e ∈ [1]
      simp; grind
    all_goals
      intro d e
      simp only [P, A, B, chain, ofNamed_dep]
      simp [Model.ofNamed]; grind
  · change ∀ e ∈ [0, 2], e ∉ [1]
    simp
  · constructor <;> intro e he
    · change e ∈ [0, 2] at he
      simp at he
      rcases he with rfl | rfl <;> rfl
    · change e ∈ [1] at he
      simp at he
      subst e; rfl
  · intro e w; split <;> rfl
  · intro w; rfl

private theorem picked (es : List Event) (w : Event) (hw : w ∈ es) (hr : 2 ∈ es) (lt : w < 2)
    (last : ∀ c ∈ es, c ≤ w ∨ c = 2) : Complete (chain es) (pick w) := by
  have label (d : Event) (hd : d ∈ es) : (chain es).label d = act d := by
    simp [chain, ofNamed_label, hd]
  refine ⟨chain_complete es, m7_iff.mpr ?_, ?_⟩
  · rintro d e ⟨rfl, rfl⟩
    refine ⟨?_, ⟨hw, hr, lt⟩, ?_⟩
    · rw [label _ hw, label _ hr]
      simp only [act, ite_eq_right (Nat.ne_of_lt lt), ite_true]
      rfl
    · intro c hc _
      rcases last c hc with before | eq
      · rcases Nat.eq_or_lt_of_le before with eq | cw
        · exact .inl (.inl eq)
        · exact .inl (.inr ⟨hc, hw, cw⟩)
      · exact .inr (.inl eq.symm)
  · intro e he read
    rw [label e he] at read
    by_cases eq : e = 2
    · exact ⟨w, rfl, eq⟩
    · simp [act, eq, Action.isRead] at read

private theorem fullA : Complete A (pick 0) :=
  picked _ _ (by decide) (by decide) (by decide) (by simp)

private theorem fullB : Complete B empty := by
  refine ⟨chain_complete [1], m7_iff.mpr (fun _ _ h => h.elim), ?_⟩
  intro e he read
  change e ∈ [1] at he
  simp at he
  subst e
  exact Bool.noConfusion read

private theorem fullP : Complete P (pick 1) :=
  picked _ _ (by decide) (by decide) (by decide) (by simp)

-- Both restricted relations are empty. The designated source crosses
-- from B to A, even though A is logically complete and has a matching write.
private theorem crossing :
    Par P A B ∧ Complete P (pick 1) ∧ RespectsBoth (pick 1) A B empty empty ∧
      A.Complete ∧ ¬ Covers A (restrict A (pick 1)) := by
  refine ⟨par, fullP, ?_, fullA.model, ?_⟩
  · constructor <;> intro d e <;>
      simp [restrict, Inside, pick, empty, A, B, chain, Model.ofNamed] <;> grind
  · rw [covers_respects_iff (projects_left par.union par.labels) fullP.edges.toCommon
      fullP.covers (respects_restrict (pick 1) A)]
    intro closed
    exact (by decide : 1 ∉ A.events) (closed (show pick 1 1 2 from ⟨rfl, rfl⟩) (by decide))

-- Conversely, prescribing complete local relations admits no M7
-- extension. The added write 1 is strictly between 0 and 2.
private theorem intervening :
    Complete A (pick 0) ∧ Complete B empty ∧
      ¬ ∃ rf, M7 P rf ∧ RespectsBoth rf A B (pick 0) empty := by
  refine ⟨fullA, fullB, ?_⟩
  rintro ⟨rf, h⟩
  have compat := ((m7_gluing_iff par.union par.labels).mp h).1
  have bad := compat.outsideLeft (show pick 0 0 2 from ⟨rfl, rfl⟩) 1 (by decide) (by decide) rfl
  simp [P, chain, ofNamed_dep] at bad

-- On a fully shared pair, taking the union would add an edge absent
-- from one of the operands. S7/I7 reject even a partial extension.
private theorem overlap :
    M7 A (pick 0) ∧ M7 A empty ∧ ¬ ∃ rf, RespectsBoth rf A A (pick 0) empty := by
  refine ⟨fullA.edges, m7_iff.mpr (fun _ _ h => h.elim), ?_⟩
  rintro ⟨rf, h⟩
  have pair : Inside A 0 2 := ⟨by decide, by decide⟩
  exact (respects_agree h 0 2 pair pair).mp ⟨rfl, rfl⟩

end Silmaril.Semantics.PwT.Fulfillment
