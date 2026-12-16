module

public import Silmaril.SSA.ResetReflection.Exit.Defs
import Silmaril.Proofs.SSA.ResetReflection.Exit

/-! Failure of the premise-only reading on an inhabited heap. -/

public section

namespace SSA.ResetReflection.Exit

open Nom SepAlg Ref SSA.Std Silmaril.SSA.FixIgnores HeapExample Exit ResetSimulation.Spin
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

/-- An identity exit from the owned cell violates the caller’s empty-heap postcondition. -/
theorem untyped_handler : ¬ TypLab (emptyExit (N := N)) .stoup invariant :=
  Proofs.untyped_handler

/-- After two rounds the cell can still be present. Both semantic typings fail. -/
theorem neither_endpoint :
    ¬ TypLab (emptyExit (N := N)) (.fix .stoup body) invariant ∧
    ¬ TypLab (emptyExit (N := N)) (hv owns (.fix .stoup body)) invariant :=
  Proofs.neither_endpoint

/-- Dropping both implicit endpoint typings gives a false implication in the original system. -/
theorem premise_alone :
    Der (Std.specs N) (HeapTypicality.effects N)
      (.eqLab (.prod invariant invariant) (onBack owns body) (hv owns (onBack owns body)) invariant) ∧
    ¬ Der (Std.specs N) (HeapTypicality.effects N)
      (.eqLab emptyExit (.fix .stoup body) (hv owns (.fix .stoup body)) invariant) :=
  Proofs.premise_alone

/-- The very same handler works for a silent loop, even in the axiom-free heap signature. -/
theorem unused_exit :
    Der (Std.specs N) (HeapTypicality.effects N)
      (.eqLab (.prod invariant invariant) (onBack owns repeatRound) (hv owns (onBack owns repeatRound)) invariant) ∧
    Der (Std.specs N) (HeapTypicality.effects N)
      (.eqLab emptyExit (.fix .stoup repeatRound) (hv owns (.fix .stoup repeatRound)) invariant) :=
  Proofs.unused_exit

/-- Even with the original matching exit contract, no target body can meet
the §4.6 effect test with this source round and this reset as the simulator. -/
theorem direct_impossible {m : Mode} {φ ψ η : Fx}
    (round : ValidLab m ((LTyR.prod invariant invariant).set Fx.one)
      (body (𝔸 := N)) (invariant.set φ))
    (map : ValidLab .tot ((invariant (𝔸 := N)).set Fx.one) (entry owns) (invariant.set η)) :
    ¬ (η.det ∨ φ.det ∧ ψ.nb) :=
  fun h => h.elim (no_det_entry map) (fun k => HeapExample.no_det round k.1)

end SSA.ResetReflection.Exit
