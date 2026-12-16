module

public import Silmaril.SSA.RARelease.Boundary.Defs
import Silmaril.Proofs.SSA.RARelease.Replay
import Mathlib.Tactic.NormNum

/-! Compacting a single snapshot can hide the write between two messages. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open RADKL
open RADKL.Boundary (pair old recent valid_pair)
open RARelease.Boundary

private theorem dense_ok : Ranks dense (pair 1) := by
  norm_num [Ranks, pair, old, recent, Msg.time, dense]

private theorem dense_after {k u : RA.WStore ℕ Bool} {e : Event 1 Bool}
    (rep : Represents dense (pair 1) old.view k) (w : Adds k e u) :
    (encodeView dense (old.view ⊔ (recent 1).view)).ts e.loc.val < e.time := by
  obtain ⟨U, H, key, hist, lt, free, _⟩ := w
  obtain ⟨K, key', data⟩ := rep.cells e.loc
  cases hist.symm.trans key'
  have hit := (data 1 true _).mpr ⟨recent 1, by simp [pair], Subsingleton.elim _ _,
    by norm_num [dense, recent, Msg.time], rfl, rfl⟩
  have ne : e.time ≠ 1 := by intro eq; rw [eq, hit] at free; cases free
  rw [at_key]
  have one : dense e.loc ((old.view ⊔ (recent 1).view) e.loc) = 1 := by
    norm_num [dense, old, recent]
  rw [one]
  omega

private theorem dense_match {h : RA.WStore ℕ Bool} (rep : Represents dense (pair 1) old.view h) :
    (raW ℕ Bool).RefAt (compile straight) (compile inspect) h := by
  apply (RARelease.refAt_iff rep).mpr
  rintro r l ⟨b, es, k, ev, rb, keep, batch⟩
  have info : b = old.view ∧ es.map Event.op = [(0, false)] ∧ r = true := by
    generalize ez : (⟨es.map Event.op, r⟩ : Plan 1 Bool Bool) = z at ev
    cases ev
    exact ⟨rfl, congrArg Plan.writes ez, congrArg Plan.result ez⟩
  obtain ⟨rfl, ops, rfl⟩ := info
  have rd : Eval (pair 1) inspect old.view (old.view ⊔ (recent 1).view) ⟨es.map Event.op, true⟩ := by
    rw [ops]
    exact .ask (recent 1) (by simp [pair]) rfl (by norm_num [old, recent, Msg.time]) .ret
  obtain ⟨u, _, ru, same⟩ := RADKL.realize rep rd
  refine ⟨_, es, u, rd, ru, same, ?_⟩
  cases batch with
  | nil => cases ops
  | cons add tail =>
    exact .cons (replay_add rb ru (overlap keep same) add (dense_after rb add)
      (fun _ ne => (ne (Subsingleton.elim _ _)).elim)) tail

private theorem spaced_fails {h : RA.WStore ℕ Bool}
    (rep : Represents (spaced (pair 1)) (pair 1) old.view h) :
    ¬ (raW ℕ Bool).RefAt (compile straight) (compile inspect) h := by
  intro ref
  obtain ⟨d, run, fit⟩ := RARelease.test rep ref .ret
  cases run with
  | ask m hit key can tail =>
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hit
    rcases hit with rfl | rfl
    · cases tail
    · cases tail
      have le := fit.1
      norm_num [old, recent] at le

theorem clock_boundary :
    (∃ h, Represents dense (pair 1) old.view h ∧
      (raW ℕ Bool).Refines (compile straight) (compile inspect) {h}) ∧
    (∃ h, Represents (spaced (pair 1)) (pair 1) old.view h ∧
      ¬ (raW ℕ Bool).RefAt (compile straight) (compile inspect) h) := by
  have hm := valid_pair 1 (by norm_num) (by norm_num)
  have ha := hm.causal old (by simp [pair])
  obtain ⟨h, rep⟩ := represents_exists hm ha dense_ok
  obtain ⟨k, rk⟩ := represents_exists hm ha (spaced_ranks _)
  refine ⟨⟨h, rep, ?_⟩, k, rk, spaced_fails rk⟩
  rintro _ rfl _ _ j
  exact dense_match (rep.frame j)

end SSA.RARelease.Proofs
