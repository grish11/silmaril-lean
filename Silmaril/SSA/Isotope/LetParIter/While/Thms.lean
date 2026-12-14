module

public import Silmaril.SSA.Isotope.LetParIter.While.Defs
import Silmaril.Proofs.SSA.Isotope.LetParIter.While.Laws

/-! # Guard, iteration and translation laws for WHILE -/

public section

namespace Silmaril.Isotope.LetParIter.While

variable {m n : Type → Type} [Monad m]

section Lawful

variable [LawfulMonad m]

@[simp] theorem branch_true (x y : m Unit) : branch (pure (.inr ())) x y = x :=
  pure_bind _ _

@[simp] theorem branch_false (x y : m Unit) : branch (pure (.inl ())) x y = y :=
  pure_bind _ _

theorem fork_comm (P : Elgot.ParallelPairing m) (x y : m Unit) :
    fork P.pair x y = fork P.pair y x :=
  Proofs.fork_comm P x y

variable [Elgot.Iterate m] [Elgot.LawfulElgotMonad m]

/-- An equation for the chosen dagger. Unfolding alone does not select a least solution. -/
theorem loop_unfold (g : m Test) (b : m Unit) :
    loop g b = branch g (seq b (loop g b)) (pure ()) :=
  Proofs.loop_unfold g b

@[simp] theorem loop_false (b : m Unit) : loop (pure (.inl ())) b = pure () := by
  rw [loop_unfold, branch_false]

theorem loop_true (b : m Unit) : loop (pure (.inr ())) b = seq b (loop (pure (.inr ())) b) := by
  conv_lhs => rw [loop_unfold, branch_true]

/-- The join completes before the next test. Neither branch gets a private copy of the loop. -/
theorem loop_fork (P : Parallel.ParOp m) (g : m Test) (x y : m Unit) :
    loop g (fork P x y) =
      branch g (P x y >>= fun _ => loop g (fork P x y)) (pure ()) := by
  conv_lhs => rw [loop_unfold]
  simp only [seq, fork, bind_assoc, pure_bind]

end Lawful

variable [Elgot.Iterate m] [Monad n] [Elgot.Iterate n]

theorem map_seq (e : Elgot.Embedding m n) (x y : m Unit) :
    e.map (seq x y) = seq (e.map x) (e.map y) :=
  e.map_bind x _

theorem map_branch (e : Elgot.Embedding m n) (g : m Test) (x y : m Unit) :
    e.map (branch g x y) = branch (e.map g) (e.map x) (e.map y) := by
  unfold branch
  rw [e.map_bind]
  exact bind_congr fun a => by cases a <;> rfl

theorem map_loop (e : Elgot.Embedding m n) (g : m Test) (b : m Unit) :
    e.map (loop g b) = loop (e.map g) (e.map b) :=
  Proofs.map_loop e g b

/-- Pure, bind and iteration preservation say nothing about the chosen product. -/
theorem map_fork (e : Elgot.Embedding m n) (P : Parallel.ParOp m) (Q : Parallel.ParOp n)
    (x y : m Unit) (h : e.map (P x y) = Q (e.map x) (e.map y)) :
    e.map (fork P x y) = fork Q (e.map x) (e.map y) := by
  simp only [fork, e.map_bind, h, e.map_pure]

section PartialState

variable {σ : Type} (g : PartialState σ Test) (b : PartialState σ Unit) (s t : σ)

/-- Exact finite execution characterization, including observable guard effects. -/
theorem returns_iff :
    ((), t) ∈ (loop g b).run s ↔ Elgot.Part.Runs (Elgot.StateT.body (step g b)) ((), s) ((), t) :=
  Elgot.Part.mem_iter_iff _ _ _

/-- Fuel counts guard visits, including the final false test. Body calls are unbounded. -/
theorem returns_iff_fuel :
    ((), t) ∈ (loop g b).run s ↔
      ∃ k, ((), t) ∈ Elgot.Part.runFor (Elgot.StateT.body (step g b)) k ((), s) :=
  Elgot.Part.mem_iter_iff_exists_fuel _ _ _

/-- Even a total body cannot supply a finite exit when every test is true. -/
theorem true_diverges : (loop (pure (.inr ())) b).run s = Part.none :=
  Proofs.true_diverges b s

end PartialState

end Silmaril.Isotope.LetParIter.While
