module

public import Silmaril.SSA.RARelease.Defs

/-! Recover the chronological sequence from the set of new messages. -/

@[expose] public section

namespace SSA.RARelease.Proofs

open Nom RA

variable {n : ℕ} {V : Type} [Nominal ℕ V] {h k l : WStore ℕ V}
  {e d : Event n V} {es fs : List (Event n V)}

theorem reader (w : Adds h e k) : k.val.val n = some (.view e.view) := by
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := w
  rw [eq, Store.put_val_self]

theorem has_add (w : Adds h e k) : Has k d ↔ Has h d ∨ d = e := by
  obtain ⟨_, H, _, key, _, free, _, eq⟩ := w
  unfold Has
  rw [eq, Store.put_val_ne _ _ (ne_of_lt d.loc.isLt)]
  by_cases same : d.loc = e.loc
  · rw [same, Store.put_val_self, key]
    simp only [Option.some.injEq, Cell.hist.injEq, exists_eq_left']
    by_cases atTime : d.time = e.time
    · rw [atTime, Hist.add_msg_self, free]
      simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_or]
      refine ⟨fun eq => ?_, fun eq => by cases eq; exact ⟨rfl, rfl⟩⟩
      cases e; cases d; cases same; cases eq.1; cases eq.2; rfl
    · rw [Hist.add_msg_ne _ _ atTime, or_iff_left (fun eq => atTime (congrArg Event.time eq))]
  · rw [Store.put_val_ne _ _ (fun eq => same (Fin.ext eq)),
      or_iff_left (fun eq => same (congrArg Event.loc eq))]

theorem new_event (w : Adds h e k) : ¬ Has h e := by
  obtain ⟨_, _, _, key, _, free, _⟩ := w
  rintro ⟨_, eq, hit⟩
  cases key.symm.trans eq
  cases free.symm.trans hit

theorem has_batch (run : Batch h es k) : Has k d ↔ Has h d ∨ d ∈ es := by
  induction run with
  | nil => simp
  | cons w _ ih => simp only [ih, has_add w, List.mem_cons, or_assoc]

theorem delta (run : Batch h es k) : d ∈ es ↔ Has k d ∧ ¬ Has h d := by
  have new : d ∈ es → ¬ Has h d := by
    induction run with
    | nil => simp
    | cons w _ ih =>
      intro mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact new_event w
      · exact fun h => ih mem ((has_add w).mpr (.inl h))
  rw [has_batch run]
  tauto

private theorem later {U} (w : Adds h e k) (key : h.val.val n = some (.view U)) :
    U.ts < e.view.ts := by
  obtain ⟨_, _, rd, _, lt, _, eq, _⟩ := w
  cases key.symm.trans rd
  refine Pi.lt_def.mpr ⟨fun j => ?_, e.loc.val, lt⟩
  by_cases hit : j = e.loc.val
  · subst j; exact lt.le
  · rw [eq, View.set_ts_ne _ _ hit]

private theorem after {U} (run : Batch h es l) (key : h.val.val n = some (.view U))
    (hit : d ∈ es) : U.ts < d.view.ts := by
  induction run generalizing U with
  | nil => simp at hit
  | cons w _ ih =>
    rcases List.mem_cons.mp hit with rfl | hit
    · exact later w key
    · exact (later w key).trans (ih (reader w) hit)

theorem sorted (run : Batch h es l) : es.Pairwise (fun e d => e.view.ts < d.view.ts) := by
  induction run with
  | nil => exact .nil
  | cons w tail ih => exact .cons (fun _ mem => after tail (reader w) mem) ih

theorem unique_hist {u} (a : Batch h es l) (b : Batch k fs u)
    (eq : RADKL.Unchanged n h k) (post : RADKL.Unchanged n l u) : es = fs := by
  let R := fun (d e : Event n V) => d.view.ts < e.view.ts
  have : Std.Antisymm R := ⟨fun _ _ u v => (not_lt_of_ge u.le v).elim⟩
  have : Std.Irrefl R := ⟨fun _ => lt_irrefl _⟩
  apply List.Pairwise.eq_of_mem_iff (r := R) (sorted a) (sorted b)
  intro d
  rw [delta a, delta b]
  unfold Has
  rw [eq _ (ne_of_lt d.loc.isLt), post _ (ne_of_lt d.loc.isLt)]

theorem unique (a : Batch h es l) (b : Batch k fs l) (eq : RADKL.Unchanged n h k) :
    es = fs := unique_hist a b eq (fun _ _ => rfl)

end SSA.RARelease.Proofs
