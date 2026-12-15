module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Proofs

open Silmaril.X86.MemoryModel.Tso
open Control V2.X86
open Cslib (LTS)

variable {T Q E S V : Type}

private theorem visible_prefix {L : LTS Q (Tick T E)} {q q' : Q} {xs ys : List E}
    (h : Visible.Runs L q (xs ++ ys) q') : ∃ a, Visible.Runs L q xs a := by
  obtain ⟨zs, run, eq⟩ := h
  induction zs generalizing q xs with
  | nil =>
    have : xs = [] := (List.append_eq_nil_iff.mp eq.symm).1
    subst xs
    exact ⟨q, [], .refl, rfl⟩
  | cons z zs ih =>
    obtain ⟨b, first, rest⟩ := LTS.MTr.cons_iff.mp run
    cases z with
    | silent t =>
      obtain ⟨a, pre, path, he⟩ := ih rest eq
      exact ⟨a, .silent t :: pre, .stepL first path, he⟩
    | env =>
      obtain ⟨a, pre, path, he⟩ := ih rest eq
      exact ⟨a, .env :: pre, .stepL first path, he⟩
    | effect t e =>
      cases xs with
      | nil => exact ⟨q, [], .refl, rfl⟩
      | cons x xs =>
        obtain ⟨heq, htail⟩ := List.cons.inj eq
        subst x
        obtain ⟨a, pre, path, he⟩ := ih rest htail
        exact ⟨a, .effect t e :: pre, .stepL first path, congrArg (e :: ·) he⟩

private theorem machine_prefix {step : S → E → S → Prop} {s v : S} {xs ys : List E}
    (h : Execution step s (xs ++ ys) v) : ∃ a, Execution step s xs a := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil _⟩
  | cons e xs ih =>
    cases h with
    | cons step rest =>
      obtain ⟨a, path⟩ := ih rest
      exact ⟨a, .cons step path⟩

variable [DecidableEq T] {act : E → Action T} {p : Policy}

private theorem first_race (es : List E) (h : History T)
    (bad : clean p h (es.map act) ≠ true) :
    ∃ pre e rest, es = pre ++ e :: rest ∧ clean p h (pre.map act) = true ∧
      detects p ((pre.map act).foldl record h) (act e) = true := by
  induction es generalizing h with
  | nil => exact (bad rfl).elim
  | cons e es ih =>
    cases hd : detects p h (act e) with
    | true => exact ⟨[], e, es, rfl, rfl, hd⟩
    | false =>
      simp only [List.map_cons, clean, hd, Bool.not_false, Bool.true_and] at bad
      obtain ⟨pre, f, rest, rfl, ok, fault⟩ := ih _ bad
      exact ⟨e :: pre, f, rest, rfl, by simp [clean, hd, ok], fault⟩

variable {L : LTS Q (Tick T E)} {step : S → E → S → Prop} {base : V → E → V → Prop}
    {q q' : Q} {s s' : S} {v : V} {es : List E}

theorem clean_or_fault (ctrl : Visible.Runs L q es q') (run : Execution step s es s')
    (replay : ∀ pre a, Execution step s pre a → clean p [] (pre.map act) = true →
      ∃ b, Execution base v pre b) :
    clean p [] (es.map act) = true ∨ Fault L act p base q v := by
  by_cases ok : clean p [] (es.map act) = true
  · exact .inl ok
  obtain ⟨pre, e, rest, rfl, cleanPre, detectsNext⟩ := first_race es [] ok
  obtain ⟨a, prefixRun⟩ := machine_prefix run
  obtain ⟨b, replayed⟩ := replay pre a prefixRun cleanPre
  have h : Visible.Runs L q ((pre ++ [e]) ++ rest) q' := by simpa using ctrl
  obtain ⟨y, prefixCtrl⟩ := visible_prefix h
  exact .inr ⟨pre, e, y, b, prefixCtrl, replayed, cleanPre, detectsNext⟩

theorem accepts_of_execution (memory : S → Mem)
    (ctrl : Visible.Runs L q es q') (run : Execution step s es s') :
    Accepts L act p step memory q q' s es (memory s') := by
  rcases clean_or_fault (act := act) (p := p) ctrl run
      (fun _ a h _ => ⟨a, h⟩) with ok | bad
  · exact .inr ⟨ctrl, ok, s', run, rfl⟩
  · exact .inl bad

theorem runs_iff_of_no_fault {P : Program x86Interface T Q} {m u : Mem} {es : List (XEvent T)}
    (h : ¬ Fault P.schedule Action.mem p SCStep q m) :
    Runs p P q q' m es u ↔ Visible.Runs (P.run sc noEnv) (q, m) es (q', u) := by
  rw [Visible.sc_iff]
  constructor
  · rintro (bad | ⟨hc, _, _, hm, rfl⟩)
    · exact (h bad).elim
    · exact ⟨hc, hm⟩
  · rintro ⟨hc, hm⟩
    exact accepts_of_execution id hc hm

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Proofs
