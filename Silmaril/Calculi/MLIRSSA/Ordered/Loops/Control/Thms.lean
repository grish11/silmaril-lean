module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Control.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Control.Finite

/-! # Finite paths, actual restarts and conditional loop exit -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops

open SSA.TypeModel (Reach)
open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)
open Relation (ReflTransGen)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {a : Row V} {Γ : SSA.Ctx (sig D)}

theorem activation_iff (body : Env M [a] → M.State → Set (Result M (.control 2 :: a)))
    (p : Carry M a) (r : Result M a ⊕ Carry M a) :
    r ∈ activation M body p ↔ unturn M r ∈ body (p.1, .unit) p.2 :=
  ⟨fun ⟨u, h, eq⟩ => by rw [← eq, Proofs.unturn_turn]; exact h,
    fun h => ⟨_, h, Proofs.turn_unturn M r⟩⟩

/-- Match an infinite sequence of completed activations. A nonreturning
inner loop need not generate any backedge of its enclosing loop. -/
theorem productive_iff (body : Code D [a] (.control 2 :: a)) (d : (interpretation M).ctx Γ) (x : Carry M a) :
    InfiniteTrace (backedge (fun p => (interpretation M).interp (loopBody (Γ := Γ) (compile body)) (d, p))) x ↔
      InfiniteTrace (backedge (activation M (run M body))) x := by
  erw [activation_eq]
  rfl

variable {X Y : Type} {f : X → Set (Y ⊕ X)} {x : X} {y : Y}

/-- Finitely many backedges followed by a completed exit activation. -/
theorem reach_iff : Reach f x y ↔ ∃ z, ReflTransGen (backedge f) x z ∧ Sum.inl y ∈ f z :=
  Proofs.reach_iff

/-- Under the invariant, some finite exit exists and no infinite sequence
of completed restarts is possible. The exit may be a fault. Progress is
essential. This does not rule out divergence *inside* a nondeterministic body. -/
theorem finite_of_rank (I : X → Prop) (rank : X → Nat)
    (progress : ∀ x, I x → (f x).Nonempty)
    (decrease : ∀ x z, I x → backedge f x z → I z ∧ rank z < rank x)
    (hx : I x) : (∃ y, Reach f x y) ∧ ¬ InfiniteTrace (backedge f) x :=
  Proofs.finite_of_rank I rank progress decrease hx

variable (step : X → Y ⊕ X)

/-- Resume the carried configuration instead of rerunning its earlier effects. -/
theorem drive_add (m n : Nat) (x : X) :
    drive step (m + n) x = (drive step m x).elim Sum.inl (drive step n) :=
  Proofs.drive_add step m n x

theorem reach_drive : Reach (fun t => {step t}) x y ↔ ∃ n, drive step n x = .inl y :=
  Proofs.reach_drive step

/-- One successful budget certificate determines the whole finite outcome set. -/
theorem drive_exact {n : Nat} (h : drive step n x = .inl y) :
    {z | Reach (fun t => {step t}) x z} = {y} :=
  Proofs.drive_exact step h

theorem sequence_singleton {E : Type} (u : E ⊕ X) (k : X → Set (E ⊕ Y)) :
    sequence {u} k = u.elim (fun e => {Sum.inl e}) k := by
  simp only [sequence, Set.mem_singleton_iff, exists_eq_left, Set.ofPred_mem_eq]

end Silmaril.MLIRSSA.Ordered.Loops
