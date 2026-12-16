module

public import Silmaril.SSA.RARelease.Boundary.Defs
import Silmaril.Proofs.SSA.RARelease.Test
import Mathlib.Tactic.NormNum

/-! Observable cross-location information in a release message. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open RADKL RARelease.Boundary Traces

private theorem key (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem init_down : Down heap (base 0).view := by
  intro i
  refine ⟨base i, ?_, rfl, rfl, le_rfl⟩
  rcases key i with rfl | rfl <;> simp [heap]

private theorem high_down : Down heap high.view := by
  intro i
  rcases key i with rfl | rfl
  · exact ⟨high, by simp [heap], rfl, rfl, le_rfl⟩
  · refine ⟨base 1, by simp [heap], rfl, by simp [base, high, Msg.time], fun j => ?_⟩
    rcases key j with rfl | rfl <;> norm_num [base, high]

private theorem terminal {d m : Msg 2 Bool} (edge : Edge heap d m) : m.time = 0 := by
  obtain ⟨hd, hm, ne, eq⟩ := edge
  simp only [heap, Finset.mem_insert, Finset.mem_singleton] at hd hm
  rcases hm with rfl | rfl | rfl
  · rfl
  · rfl
  rcases hd with rfl | rfl | rfl
  · norm_num [high, base, Msg.time] at eq
  · norm_num [high, base, Msg.time] at eq
  · exact (ne rfl).elim

theorem heap_valid : ValidMem heap := by
  refine ⟨⟨high, by simp [heap]⟩, ?_, ?_, ?_, ?_⟩
  · norm_num [heap, base, high, Msg.time]
  · simp [heap, base, high, Msg.time]
  · intro m hit
    simp only [heap, Finset.mem_insert, Finset.mem_singleton] at hit
    rcases hit with rfl | rfl | rfl
    · exact init_down
    · exact init_down
    · exact high_down
  · intro m path
    have t : m.time = 0 := by
      cases path with
      | single e => exact terminal e
      | tail _ e => exact terminal e
    rw [t]
    simp [heap, Msg.time, high, base]

private theorem take_high :
    Eval heap acquireSend (base 0).view ((base 0).view ⊔ high.view) ⟨[(1, true), (0, true)], true⟩ :=
  .ask high (by simp [heap]) rfl (by norm_num [base, high, Msg.time]) .ret

theorem histories_distinct {c h} (rep : Represents c heap (base 0).view h) :
    ∃ l, (raW ℕ Bool).Exits (compile acquireSend) h ∅ true l ∧
      ∀ B v u, (raW ℕ Bool).Exits (compile send) h B v u → ¬ Unchanged 2 l u := by
  obtain ⟨k, _, rb, keep⟩ := RADKL.realize rep take_high
  obtain ⟨es, l, ops, batch⟩ := can_emit (owns rb) [(1, true), (0, true)]
  have hit : Output acquireSend c heap (base 0).view h true l :=
    ⟨_, es, k, by rw [ops]; exact take_high, rb, keep, batch⟩
  refine ⟨l, realize rep hit, ?_⟩
  intro B v u run same
  obtain ⟨_, _, eq, d, fs, j, ev, rd, rest, pubs⟩ := decode rep ⟨B, v, u, run, rfl⟩
  cases (Nom.Res.eq_of_mk_eq_mk_empty eq).1
  have sameEvents := unique_hist batch pubs (overlap keep rest) same
  subst fs
  have init : d = (base 0).view := by
    generalize ez : (⟨es.map Event.op, v⟩ : Plan 2 Bool Bool) = z at ev
    cases ev; rfl
  subst d
  cases batch with
  | nil => cases ops
  | @cons _ e _ _ _ w _ =>
    cases pubs with
    | cons w' _ =>
      have loc : e.loc = 1 := congrArg Prod.fst (List.cons.inj ops).1
      have ne : (0 : Fin 2) ≠ e.loc := by rw [loc]; decide
      have eq := ((first rb w).2 0 ne).trans ((first rd w').2 0 ne).symm
      have le := (compare rep.ranks rb.down rd.down 0).mp eq.le
      norm_num [base, high] at le

theorem observable :
    Incl (concrete acquireSend) (concrete send) ∧ Incl (concrete send) (concrete acquireSend) ∧
    ¬ (raW ℕ Bool).Refines (compile acquireSend) (compile send) (compatible 2 Bool) := by
  obtain ⟨pq, qp⟩ := RADKL.unused 0 send
  refine ⟨prefix_concrete pq, prefix_concrete qp, fun ref => ?_⟩
  obtain ⟨_, ev, fit⟩ := RARelease.refines_iff.mp ref _ _ _ _ heap_valid init_down take_high
  cases ev
  have eq := fit.2 0 (by decide)
  norm_num [base, high] at eq

end SSA.RARelease.Proofs
