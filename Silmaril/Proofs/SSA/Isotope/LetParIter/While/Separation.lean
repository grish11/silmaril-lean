module

public import Silmaril.SSA.Isotope.LetParIter.While.Examples.Separation.Defs

public section

namespace Silmaril.Isotope.LetParIter.While.Counter.Proofs

variable {A B C D : Type}

theorem swap (x : M A) (y : M B) :
    Prod.swap <$> snapshot x y = snapshot y x := by
  apply StateT.ext
  intro s
  simp only [← bind_pure_comp, StateT.run_bind, StateT.run_pure]
  simp only [StateT.run, snapshot]
  rcases Part.eq_none_or_eq_some (x s) with hx | ⟨a, hx⟩ <;>
    rcases Part.eq_none_or_eq_some (y s) with hy | ⟨b, hy⟩ <;> simp [hx, hy, add_comm]

private theorem run_snapshot (x : M A) (y : M B) (s : Int) :
    (snapshot x y).run s =
      x.run s >>= fun a => y.run s >>= fun b => pure ((a.1, b.1), a.2 + b.2 - s) := rfl

theorem natural (f : A → C) (g : B → D) (x : M A) (y : M B) :
    Prod.map f g <$> snapshot x y = snapshot (f <$> x) (g <$> y) := by
  apply StateT.ext
  intro s
  simp only [StateT.run_map, run_snapshot, map_bind, bind_map_left, map_pure]
  rfl

theorem assoc (x : M A) (y : M B) (z : M C) :
    (fun p : (A × B) × C => (p.1.1, p.1.2, p.2)) <$> snapshot (snapshot x y) z =
      snapshot x (snapshot y z) := by
  apply StateT.ext
  intro s
  simp only [StateT.run_map, run_snapshot, bind_assoc, map_bind, pure_bind, map_pure]
  apply bind_congr
  intro a
  apply bind_congr
  intro b
  apply bind_congr
  intro c
  rw [show a.2 + b.2 - s + c.2 - s = a.2 + (b.2 + c.2 - s) - s by omega]

theorem rightUnit (x : M A) :
    Prod.fst <$> snapshot x (pure ()) = x := by
  apply StateT.ext
  intro s
  simp [StateT.run_map, run_snapshot, StateT.run_pure]

private theorem go (k s : Int) : (loop test (add k)).run s =
    if s < 8 then (loop test (add k)).run (s + 1 + k) else Part.some ((), s + 1) := by
  have ha (t : Int) : (add k).run t = pure ((), t + k) := rfl
  have hg (t : Int) : test.run t = pure (if t < 8 then .inr () else .inl (), t + 1) := rfl
  conv_lhs => rw [loop_unfold]
  by_cases h : s < 8 <;>
    simp only [branch, seq, StateT.run_bind, hg, h, ↓reduceIte, pure_bind,
      Sum.elim_inl, Sum.elim_inr, ha, StateT.run_pure]
  rfl

theorem separate : (fork snapshot (loop test (add 1)) (loop test (add 2))).run 0 =
    Part.some ((), 19) := by
  have one : (loop test (add 1)).run 0 = Part.some ((), 9) := by
    simp [go 1 0, go 1 2, go 1 4, go 1 6, go 1 8]
  have two : (loop test (add 2)).run 0 = Part.some ((), 10) := by
    simp [go 2 0, go 2 3, go 2 6, go 2 9]
  simp [fork, StateT.run_map, run_snapshot, one, two]

theorem mem_join (x y : M Unit) (s t : Int) :
    ((), t) ∈ (fork snapshot x y).run s ↔
      ∃ l r, ((), l) ∈ x.run s ∧ ((), r) ∈ y.run s ∧ t = l + r - s := by
  simp only [fork, StateT.run_bind, StateT.run_pure, run_snapshot, bind_assoc, pure_bind]
  have one (p : Unit → Prop) : (∃ i, p i) ↔ p () := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
  simp [Part.mem_bind_iff, Prod.exists, one]

theorem join_none (x y : M Unit) (s : Int) :
    (fork snapshot x y).run s = Part.none ↔ x.run s = Part.none ∨ y.run s = Part.none := by
  simp only [Part.eq_none_iff, Prod.forall]
  have all (p : Unit → Prop) : (∀ i, p i) ↔ p () := ⟨fun h => h (), fun h _ => h⟩
  simp only [all, mem_join]
  constructor
  · intro h
    by_cases e : ∃ l, ((), l) ∈ x.run s
    · obtain ⟨l, hl⟩ := e
      exact .inr (fun r hr => h (l + r - s) ⟨l, r, hl, hr, rfl⟩)
    · exact .inl (fun l hl => e ⟨l, hl⟩)
  · rintro (h | h) _ ⟨l, r, hl, hr, _⟩
    · exact h l hl
    · exact h r hr

theorem distinguishes :
    evalPar add (fun _ => test) snapshot program ≠
      evalPar add (fun _ => test) snapshot independent := by
  intro h
  have e := congrArg (fun (c : M Unit) => c.run 0) h
  change (loop test body).run 0 =
    (fork snapshot (loop test (add 1)) (loop test (add 2))).run 0 at e
  simp [two_forks, separate] at e

end Silmaril.Isotope.LetParIter.While.Counter.Proofs
