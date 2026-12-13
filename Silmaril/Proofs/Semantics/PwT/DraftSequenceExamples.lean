module

import Silmaril.Semantics.PwT.DraftInit.Thms

/-! Coalescing, the initializer specialization and the scope of S3. -/

namespace Silmaril.Semantics.PwT

-- S1 can share every name. The order restriction then forces the
-- entire supported relation, even though the event list is doubled.
example {a : DraftRead} {A : Model} (wa : a.LawsOn A) :
    a.SeqOn (DraftRead.buildOn A A A.dep (dep_irrefl A) (dep_trans A)) A A :=
  (DraftRead.buildOn_iff wa wa _ _ _).mpr
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

-- The general builder recovers the old literal result judgment.
example {a : DraftRead} {α : ThreadId} {B : Model} {h : Event} {i : Value}
    (rd : a.Result α B) (hi : i ∈ a.values) (fresh : h ∉ B.events) (one : ∃! e, e ∈ B.events) :
    let A := a.initWrite α h i
    let P := DraftRead.buildOn A B B.dep (dep_irrefl B) (dep_trans B)
    a.InitSeq α h i B P ∧ a.CompleteOn P := by
  let A := a.initWrite α h i
  have compat : (SeqBuilder.t A B B.dep).Compatible := by
    refine ⟨fun e he mem => (fresh (List.mem_singleton.mp he ▸ mem)).elim, ?_, fun _ _ _ _ => Iff.rfl⟩
    intro d hd e he
    rw [List.mem_singleton.mp hd, List.mem_singleton.mp he]
    exact iff_of_false (dep_irrefl B h) (dep_irrefl A h)
  have s := (DraftRead.buildOn_iff (a.initWrite_complete α h i hi).laws rd.lawsOn
    B.dep (dep_irrefl B) (dep_trans B)).mpr compat
  exact ⟨(DraftRead.initSeq_iff rd hi h _).mpr s, (s.init_complete_iff rd hi).mpr one⟩

private def x : Loc := ⟨1, by decide⟩
private def r : Reg := ⟨2, by decide⟩
private def g : Formula := .eqEE (.reg r) (.val 0)

private def a : DraftRead where
  values := [0, 1]
  zero := by decide
  one := by decide
  events := [5, 6]
  r := r
  x := x
  mode := .relaxed
  readMode := .inl rfl
  value := fun _ => 0
  inRange := by simp
  guard := fun e => if e = 5 then g else g.neg

private noncomputable def A : Model :=
  a.named initThread (fun _ _ => False) (fun _ h => h) (fun h _ => h)

private theorem rd : a.Result initThread A := by
  have raw : a.Clauses initThread A := (DraftRead.clauses_named_iff _ _ _ _ _).mpr
    ⟨by simp [DraftRead.ExclusiveOn, a], by simp [a]; exact ⟨rfl, rfl⟩⟩
  exact raw.result_iff.mpr (by intro w _; simp [DraftRead.Active, a]; grind)

-- Qx is true, r and x are 0, and the active event register is 1.
-- This is in-domain but deliberately inconsistent with the load label.
private def w : World := ⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => true⟩

private theorem dom : a.InDomain w := by simp [DraftRead.InDomain, a, w]

private theorem vacuous (D : EventSet) : (A.transform D .ff).Holds w := by
  rw [rd.toClauses.holds_transform D .ff dom]
  change (∀ e ∈ a.events, (a.guard e).Holds w →
    ((a.pre e).Holds w → a.value e = w.ereg e ∨ (¬ D e ∧ w.loc x = w.ereg e)) →
    Formula.ff.Holds _) ∧ _
  simp [DraftRead.Active, DraftRead.pre, a, w, g, Formula.Holds, Formula.eval, Expr.eval]
  rfl

-- M3a makes the all-name S3 equation impossible for every right operand.
example : a.Result initThread A ∧ ∀ P B, a.SeqOn P A B →
    ¬ ∀ e, a.EquivOn (P.pre e) (DraftRead.seqCondition P A B e) := by
  refine ⟨rd, ?_⟩
  intro P B s all
  exact holds_ff w ((s.all_names_iff.mp all w dom).mp (vacuous _))

private def skip := DraftRead.withOutside Model.init .ff

private theorem skipLaw : a.LawsOn skip :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl,
   fun _ _ _ ent => ent, fun _ _ _ _ _ _ test => test, fun _ _ t => t⟩

-- On the carrier there is a result, but the inactive name 6
-- acquires a true precondition at w. The fixed left model cannot
-- itself be the result. This is not a statement-set comparison.
example : (∃ P, a.SeqOn P A skip) ∧ ¬ a.SeqOn A A skip := by
  constructor
  · refine ⟨_, (DraftRead.buildOn_iff rd.lawsOn skipLaw A.dep (dep_irrefl A) (dep_trans A)).mpr ?_⟩
    have no (e : Event) : e ∉ skip.events := List.not_mem_nil
    exact ⟨fun e _ he => (no e he).elim, fun _ _ _ _ => Iff.rfl, fun d hd => (no d hd).elim⟩
  · intro s
    have extra : (DraftRead.seqCondition A A skip 6).Holds w :=
      (holds_disj _ _ _).mpr (.inr (vacuous _))
    have bad := (s.pre 6 (by decide) w dom).mpr extra
    change (g.neg.conj (.q x)).Holds w at bad
    rw [holds_conj, holds_neg] at bad
    exact bad.1 rfl

end Silmaril.Semantics.PwT
