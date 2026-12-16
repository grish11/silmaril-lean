module

public import Silmaril.Calculi.MLIRSSA.Ordered.Thms
public import Silmaril.SSA.Krishnaswami.Model.RelMonad.Part1.Thms

/-!
# Finite outcomes of ordered MLIR with feedback

Extend the semantics of the existing grouped blocks to arbitrary primitive
relations. Use Neel Krishnaswami's reachability predicate for completed
feedback activations. A missing outcome carries no divergence claim.
-/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops

open Silmaril.SSA.RVSDG (Dialect Locals Tuple)
open Silmaril.SSA.RVSDG.OrderedRuntime.Structured (Values)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code)

variable {V : Type} {D : Dialect.{0,0} V PUnit} {g : Scope V} {a b : Row V}

/-- A primitive can return, fault with a possibly changed state, have
several outcomes, or be disabled at a particular input. -/
structure Model (D : Dialect.{0,0} V PUnit) where
  value : V → Type
  State : Type
  Fault : Type
  step {a b : Row V} : D a b → Tuple (Values value) a → State →
    Set ((Fault × State) ⊕ (Tuple (Values value) b × State))

abbrev Env (M : Model D) := Locals (Values M.value)
abbrev Data (M : Model D) := Tuple (Values M.value)
abbrev Carry (M : Model D) (a : Row V) := Data M a × M.State
abbrev Result (M : Model D) (a : Row V) := (M.Fault × M.State) ⊕ Carry M a

def deterministic (M : Ordered.Model D) : Model D where
  value := M.value
  State := M.State
  Fault := M.Fault
  step f x s := {encode (M.step f x s)}

/-- Resume only on success. Bypass the continuation on every fault. -/
def sequence {E X Y : Type} (u : Set (E ⊕ X)) (k : X → Set (E ⊕ Y)) : Set (E ⊕ Y) :=
  {z | ∃ r ∈ u, z ∈ Sum.elim (fun e => {Sum.inl e}) k r}

/-- Fault and selector zero leave the loop. Selector one alone takes
a backedge. Both successful alternatives use the newly computed carry. -/
def turn (M : Model D) : Result M (.control 2 :: a) → Result M a ⊕ Carry M a
  | .inl e => .inl (.inl e)
  | .inr (.cons i xs, s) => if i.down = 0 then .inl (.inr (xs, s)) else .inr (xs, s)

/-- The first body activation is mandatory. A fresh scope is used
even when the carry is empty. -/
def activation (M : Model D)
    (body : Env M [a] → M.State → Set (Result M (.control 2 :: a))) (p : Carry M a) :
    Set (Result M a ⊕ Carry M a) :=
  turn M '' body (p.1, .unit) p.2

/-- Finite execution of the actual typed syntax, including nested
feedback and isolated multiway choices. -/
def run (M : Model D) :
    {g : Scope V} → {b : Row V} → Code D g b → Env M g → M.State → Set (Result M b)
  | _, _, .yield w, env, s => {.inr (w.read .nil env, s)}
  | _, _, .prim f w k, env, s =>
      sequence (M.step f (w.read .nil env) s) fun r => run M k (env.snoc r.1) r.2
  | _, _, .choose w arms k, env, s =>
      let .cons i x := w.read .nil env
      sequence (run M (arms i.down) (x, .unit) s) fun r => run M k (env.snoc r.1) r.2
  | _, _, .feedback w body k, env, s =>
      sequence {z | SSA.TypeModel.Reach (activation M (run M body)) (w.read .nil env, s) z}
        fun r => run M k (env.snoc r.1) r.2

end Silmaril.MLIRSSA.Ordered.Loops
