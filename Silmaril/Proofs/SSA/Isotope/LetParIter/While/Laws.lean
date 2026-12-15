module

public import Silmaril.SSA.Isotope.LetParIter.While.Defs

public section

namespace Silmaril.Isotope.LetParIter.While.Proofs

variable {m n : Type → Type} [Monad m] [LawfulMonad m]

theorem fork_comm (P : Elgot.ParallelPairing m) (x y : m Unit) :
    fork P.pair x y = fork P.pair y x := by
  simp only [fork]
  rw [← P.swap x y, ← bind_pure_comp, bind_assoc]
  simp only [pure_bind]

variable [Elgot.Iterate m]

theorem loop_unfold [Elgot.LawfulElgotMonad m] (g : m Test) (b : m Unit) :
    loop g b = branch g (seq b (loop g b)) (pure ()) := by
  unfold loop
  conv_lhs => rw [congrFun (Elgot.LawfulElgotMonad.fixpoint (step g b)) ()]
  unfold branch step seq
  rw [bind_assoc]
  apply bind_congr
  intro a
  cases a <;> simp only [Sum.elim_inl, Sum.elim_inr, bind_assoc, pure_bind]

variable [Monad n] [Elgot.Iterate n]

omit [LawfulMonad m] in
theorem map_loop (e : Elgot.Embedding m n) (g : m Test) (b : m Unit) :
    e.map (loop g b) = loop (e.map g) (e.map b) := by
  unfold loop
  rw [e.map_iter]
  congr 1
  funext u
  unfold step
  rw [e.map_bind]
  apply bind_congr
  intro a
  cases a <;> simp [e.map_bind, e.map_pure]

theorem true_diverges {σ : Type} (b : PartialState σ Unit) (s : σ) :
    (loop (pure (.inr ())) b).run s = Part.none := by
  apply Part.eq_none_iff.mpr
  intro t ht
  refine Elgot.Part.iter_induction (Elgot.StateT.body (step (pure (.inr ())) b))
    (fun _ _ => False) ?_ (fun _ _ _ _ ih => ih) ht
  intro a c h
  simp only [Elgot.StateT.body, step, pure_bind, Sum.elim_inr, StateT.run_bind,
    StateT.run_pure, bind_assoc, Function.comp_apply, Elgot.StateT.distribute] at h
  simp at h

end Silmaril.Isotope.LetParIter.While.Proofs
