module

import Silmaril.Semantics.PwT.DraftReadResult.Thms

/-! Def. 9.4 with two alternative names, one of them listed twice. -/

namespace Silmaril.Semantics.PwT

private def x : Loc := ⟨1, by decide⟩
private def r : Reg := ⟨2, by decide⟩
private def p : Formula := .eqEE (.reg r) (.val 0)

private def splitRead : DraftRead where
  values := [0, 1]
  zero := by decide
  one := by decide
  events := [6, 5, 6]
  r := r
  x := x
  mode := .relaxed
  readMode := .inl rfl
  value := fun e => if e = 5 then 0 else 1
  inRange := by simp
  guard := fun e => if e = 5 then p else p.neg

private noncomputable def unordered (a : DraftRead) : Model :=
  a.named initThread (fun _ _ => False) (fun _ h => h) (fun h _ => h)

private theorem exclusive : Exclusive splitRead.events splitRead.guard := by
  simp [Exclusive, splitRead, Formula.Satisfiable]

private theorem covered (w : World) : splitRead.Active w := by
  simp [DraftRead.Active, splitRead]
  grind

private theorem fresh (e : Event) : (splitRead.guard e).usedERegs = [] := by
  change (if e = 5 then p else p.neg).usedERegs = []
  split <;> rfl

private theorem splitResult (a : DraftRead) (names : a.events = splitRead.events)
    (guards : a.guard = splitRead.guard) (edge : Event → Event → Prop)
    (irr : ∀ e, ¬ edge e e) (trans : ∀ {d e f}, edge d e → edge e f → edge d f) :
    a.Result initThread (a.named initThread edge irr trans) := by
  have raw := (DraftRead.clauses_named_iff a initThread edge irr trans).mpr
    (show a.ExclusiveOn ∧ (∀ e ∈ a.events, (a.guard e).usedERegs = []) by
      rw [DraftRead.ExclusiveOn, names, guards]
      exact ⟨fun w _ e he f hf ge gf =>
        exclusive e he f hf ⟨w, (holds_conj _ _ _).mpr ⟨ge, gf⟩⟩, fun e _ => fresh e⟩)
  apply raw.result_iff.mpr
  intro w _
  simpa only [DraftRead.Active, names, guards] using covered w

private theorem coq : Read (DraftRead.withOutside (unordered splitRead) .tt)
    initThread r .relaxed x splitRead.value splitRead.guard := by
  apply (DraftRead.named_coq_iff splitRead initThread _ _ _).mpr
  exact ⟨rfl, exclusive, covered, fresh, by simp⟩

-- Padding preserves the projection. The relaxed candidate satisfies
-- both rules with their respective outside conventions.
example : let P := unordered splitRead
    splitRead.Result initThread P ∧ Denotes initThread (.read r x .relaxed) (DraftRead.withOutside P .tt) ∧
    P.core = (DraftRead.withOutside P .tt).core ∧ P.pre 7 = .ff ∧ (DraftRead.withOutside P .tt).pre 7 = .tt :=
  ⟨splitResult splitRead rfl rfl _ _ _, .read coq, rfl, rfl, rfl⟩

-- The reverse comparison does not require the same enumeration.
private def shorter : DraftRead := { splitRead with events := [5, 6], inRange := by simp [splitRead] }

example : shorter.Result initThread
    (DraftRead.withOutside (DraftRead.withOutside (unordered splitRead) .tt) .ff) := by
  apply (DraftRead.of_coq_iff (a := shorter) coq (by
    change ∀ e, e ∈ [6, 5, 6] ↔ e ∈ [5, 6]
    simp)).mpr
  refine ⟨rfl, ?_⟩
  intro e he w _
  change e ∈ [6, 5, 6] at he
  simp at he
  rcases he with (rfl | rfl | rfl) <;> rfl

-- Coverage and R6 still hold for acquire. No choice of Coq
-- witnesses gives this result, even after changing M3a to true.
private def acquiring : DraftRead :=
  { splitRead with mode := .acquire, readMode := .inr (.inl rfl) }

example : acquiring.Result initThread (unordered acquiring) ∧
    ¬ Denotes initThread (.read r x .acquire) (DraftRead.withOutside (unordered acquiring) .tt) := by
  have rd : acquiring.Result initThread (unordered acquiring) := splitResult acquiring rfl rfl _ _ _
  exact ⟨rd, rd.toClauses.nonrelaxed (by decide)⟩

-- M6 permits an edge between the two distinct alternative names.
private noncomputable def ordered : Model :=
  splitRead.named initThread (· < ·) Nat.lt_irrefl Nat.lt_trans

example : splitRead.Result initThread ordered ∧ ordered.dep 5 6 ∧
    ¬ Denotes initThread (.read r x .relaxed) (DraftRead.withOutside ordered .tt) := by
  have de : ordered.dep 5 6 := (DraftRead.named_dep _ _ _ _ _ 5 6).mpr (by simp [splitRead])
  refine ⟨splitResult splitRead rfl rfl _ _ _, de, ?_⟩
  intro den
  cases den with
  | read rd => exact rd.dep 5 6 de

-- One exclusive guard can leave a valuation uncovered. The raw
-- clauses then hold, but X2 prevents a finite-domain PwT result.
private def partialRead : DraftRead :=
  { splitRead with events := [5], inRange := by simp [splitRead] }

example : partialRead.Clauses initThread (unordered partialRead) ∧
    ¬ partialRead.Result initThread (unordered partialRead) := by
  have raw : partialRead.Clauses initThread (unordered partialRead) :=
    (DraftRead.clauses_named_iff _ _ _ _ _).mpr
      ⟨by simp [DraftRead.ExclusiveOn, partialRead], fun e _ => fresh e⟩
  refine ⟨raw, ?_⟩
  rw [raw.result_iff]
  intro cover
  let w : World := ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => true⟩
  have bad := cover w (by simp [DraftRead.InDomain, partialRead, splitRead, w])
  simp [DraftRead.Active, partialRead, splitRead, p, Formula.Holds, Formula.eval, Expr.eval, w] at bad

end Silmaril.Semantics.PwT
