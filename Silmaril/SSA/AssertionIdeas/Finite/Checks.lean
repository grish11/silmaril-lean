module

public import Silmaril.SSA.AssertionIdeas.Finite.Source.Thms
public import Silmaril.SSA.AssertionIdeas.Flow.Thms

/-! # Executable finite checks on source terms and a two-stage fault -/

namespace Silmaril.SSA.AssertionIdeas.Finite

private def machine (test : Bool → Bool) (action : Row Bool Unit) : Machine Bool Flow.sig where
  base := Empty.elim
  enum i := i.elim
  pop i := i.elim
  eop
    | .test => fun _ h => some (if test h then [((), h)] else [])
    | .step => fun _ => action

private def agrees (test : Bool → Bool) (action : Row Bool Unit)
    (r s : _root_.SSA.Reg Flow.sig [] Flow.exit) : Bool :=
  let M := machine test action
  letI : DecidableEq (M.impl.lty Flow.exit) := inferInstanceAs (DecidableEq Unit)
  M.compare r s (fun _ _ => true) (fun _ _ => true)

private def spin : _root_.SSA.Reg Flow.sig [] Flow.exit :=
  .app (.fix .stoup (.snd .stoup)) .unit

-- One observable state passes the test. The action can also leave it.
example : agrees not (fun h => some [((), h), ((), !h)]) Flow.once Flow.twice = true := by
  decide +kernel

-- A test insensitive to the bit does not force idempotence.
example : agrees (fun _ => true) (fun h => some [((), !h)]) Flow.once Flow.twice = false := by
  decide +kernel

-- A rejected guard suppresses even a fault. A self-loop has no finite returns.
example : agrees (fun _ => false) (fun _ => none) Flow.once spin = true := by
  decide +kernel

private def delayed (_ : Unit) : Row Bool (Unit ⊕ Unit)
  | false => some [(.inl (), false), (.inr (), true)]
  | true => none

-- The fault after the back edge overrides the immediate successful exit.
example : loop (fun x => row (delayed x)) () (fun _ => true) false = false := by
  decide +kernel

-- Equal faults satisfy untyped equivalence, but fail both typings.
example :
    let M := machine (fun _ => true) (fun _ => none)
    letI : DecidableEq (M.impl.lty Flow.exit) := inferInstanceAs (DecidableEq Unit)
    M.equates Flow.once Flow.twice = true ∧
      M.compare Flow.once Flow.twice (fun _ _ => true) (fun _ _ => true) = false := by
  decide +kernel

end Silmaril.SSA.AssertionIdeas.Finite
