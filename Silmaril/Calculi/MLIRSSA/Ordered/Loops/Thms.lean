module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Deterministic
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Validation
public import Silmaril.Calculi.SSABridge.Relational.Thms
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Stateless

/-! # Cyclic ordered MLIR, Neel Krishnaswami's λ_iter and native λSSA -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops

open Silmaril.SSA.RVSDG (Dialect Locals Tuple)
open Silmaril.SSA.RVSDG.OrderedRuntime.Structured (Values)
open Silmaril.SSA.RVSDG.NestedTheta.Institution
open Silmaril.SSA.RVSDG.MLIR.Graph
open Feedback (Code)
open Silmaril.Calculi.SSABridge

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Loops.Model D)
  {g : Scope V} {a b : Row V} {A : Stateless.Signature.{0,0} V}

/-- Exact agreement with the existing grouped MLIR relation at *all*
feedback depths, with no totality assumption about the loops. -/
theorem stateless_iff (m : Stateless.Model.{0,0,0} A) (c : Code A.pure g b)
    (env : Locals (Values m.value) g) (y : Tuple (Values m.value) b) :
    Sum.inr (y, ()) ∈ run (deterministic (stateless m)) c env () ↔ Feedback.Block.Exec m c env y :=
  Proofs.stateless_iff m c env y

theorem stateless_productive (m : Stateless.Model.{0,0,0} A)
    (body : Code A.pure [a] (.control 2 :: a)) (x : Tuple (Values m.value) a) :
    InfiniteTrace (backedge (activation (deterministic (stateless m))
      (run (deterministic (stateless m)) body))) (x, ()) ↔ Feedback.Productive body m x :=
  Proofs.stateless_productive m body x

/-- A syntactic certificate validates all finite ordered effects in every
relational model. This implication alone makes no productivity claim. -/
theorem validate {c d : Code D g b} (h : SSA.Eqv (lower c) (lower d)) : run M c = run M d :=
  (satisfaction M c d).1 ((interpretation M).sound h)

def region (c : Code D g b) : Isotope.LambdaSSA.Region (Op (sig D)) := toRegion (lower c)

theorem region_typed (c : Code D g b) :
    (region c).HasType [typeCode (B := (sig D).Base) (frame g)] [typeCode (outcome b)] :=
  toRegion_typed (lower c)

def Returns (env : Env M g) (s : M.State) (r : Isotope.LambdaSSA.Region (Op (sig D)))
    (l : Nat) (v : Isotope.Value (Relational.Atom (interpretation M))) : Prop :=
  Isotope.LambdaSSA.Semantics.Region.Eval (Relational.step (interpretation M))
    (Isotope.Morphism.SSAIter.envOfBound (Relational.environment (interpretation M) [frame g]
      (.unit, (env, s)))) r () l v ()

/-- Source faults are finite tagged exits. Disabled paths add no return. -/
theorem returns_iff (c : Code D g b) (env : Env M g) (s : M.State)
    (l : Nat) (v : Isotope.Value (Relational.Atom (interpretation M))) :
    Returns M env s (region c) l v ↔
      l = 0 ∧ ∃ y ∈ run M c env s, Relational.pack (interpretation M) (outcome b) y = v := by
  erw [Returns, region, Relational.region_iff, lower_correct]
  rfl

theorem region_satisfaction (c d : Code D g b) :
    (∀ (env : Env M g) s l v, Returns M env s (region c) l v ↔ Returns M env s (region d) l v) ↔
      run M c = run M d := by
  erw [← satisfaction, Relational.interp_eq_iff]
  exact ⟨fun h ⟨_, env, s⟩ => h env s, fun h env s => h (.unit, (env, s))⟩

end Silmaril.MLIRSSA.Ordered.Loops
