module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Control.Thms

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Ordered.Model D)
  {g : Scope V} {a b : Row V}

private theorem sequence_bind {E S X Y : Type} (q : EStateM E S X) (k : X → EStateM E S Y) (s : S) :
    sequence {encode (q s)} (fun r => {encode (k r.1 r.2)}) = {encode ((q >>= k) s)} := by
  rw [sequence_singleton]
  change _ = {encode (EStateM.bind q k s)}
  unfold EStateM.bind
  cases q s <;> rfl

theorem acyclic_eq (c : Code D g b) (h : Acyclic c) (env : Ordered.Env M g) (s : M.State) :
    run (deterministic M) c env s = {encode (execute M c h env s)} := by
  induction c generalizing s with
  | feedback => exact h.elim
  | «yield» w => erw [run, execute]; rfl
  | prim f w k ih =>
    erw [run, execute, ← sequence_bind]
    exact congrArg _ (funext fun r => ih h (env.snoc r.1) r.2)
  | choose w arms k ha hk =>
    erw [run, execute]
    cases hw : w.read .nil env with
    | cons i x =>
      erw [hw, ← sequence_bind]
      exact congrArg₂ sequence (ha i.down (h.1 i.down) _ s)
        (funext fun r => hk h.2 (env.snoc r.1) r.2)

end Silmaril.MLIRSSA.Ordered.Loops.Proofs
