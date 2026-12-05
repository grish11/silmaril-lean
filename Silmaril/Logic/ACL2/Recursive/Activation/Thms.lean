module

public import Silmaril.Logic.ACL2.Recursive.Activation.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Recursive

variable {S : Signature} {B : Block S} {M : Model S}

/-- Guard closure. If every guarded call's body sends the guard to each of its activations, then
every activation reached from a guarded call is guarded. -/
theorem Block.reaches_guarded (guard : Call B.members M.primitives.Value → Prop)
    (step : ∀ state, guard state → (B.body state.symbol).CallsSatisfy M state.args guard)
    {start state : Call B.members M.primitives.Value} (initial : guard start)
    (reaches : B.Reaches M start state) : guard state := by
  induction reaches with
  | refl => exact initial
  | tail _ activates ih => exact activates guard (step _ ih)

/-- With a termination witness, each activation is smaller than its caller, so no chain of
activations is infinite. -/
theorem Block.activates_wellFounded {lt : Call B.members M.primitives.Value →
      Call B.members M.primitives.Value → Prop}
    (wf : WellFounded lt) (h : B.TerminatesBy M lt) :
    WellFounded (fun next state => B.Activates M state next) :=
  Subrelation.wf (fun {_ state} activates => activates _ (h state)) wf

end Silmaril.Logic.ACL2.Recursive
