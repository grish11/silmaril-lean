module

public import Silmaril.SSA.CalculusInstitution.Freyd
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-! # A non-injective signature map can create valid equations -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Examples

open CategoryTheory _root_.SSA

universe w v u

/-- Two pure instructions with the same profile and a single base sort. -/
abbrev bits : Sig where
  Base := Unit
  POp := Bool
  EOp := Empty
  psrc _ := .unit
  ptrg _ := .base ()
  esrc := Empty.elim
  etrg := Empty.elim

def collapse : SigMap bits bits :=
  { SigMap.identity bits with pop := fun _ => true }

def constants : Equation (direct .pure) bits :=
  ⟨([], .base ()), .pop false .unit, .pop true .unit⟩

def bitInterp : Interp bits TypeModel.rel.{0} where
  base _ := Bool
  pop p := ↾fun _ => p
  eop e := e.elim

def witness : (Freyd.pure.{0, 0, 1}.categorical.room bits).Mod :=
  ⟨⟨⟨Type, TypeModel.rel⟩, bitInterp⟩⟩

theorem separated : ¬ (Freyd.pure.{0, 0, 1}.categorical.room bits).Sat witness constants.native := by
  change ¬ bitInterp.interpP constants.lhs = bitInterp.interpP constants.rhs
  simp only [constants, Interp.interpP]; intro h
  exact Bool.false_ne_true (congrArg (fun f : PUnit ⟶ Bool => f .unit) h)

theorem identified (M : (Freyd.pure.{w, v, u}.categorical.room bits).Mod) :
    (Freyd.pure.{w, v, u}.categorical.room bits).Sat M (constants.native.map collapse) := by
  let I := Freyd.restrict collapse M.as.2
  change I.interpP constants.lhs = I.interpP constants.rhs
  simp only [constants, Interp.interpP]; rfl

theorem no_expansion : ¬ ∃ M, (Freyd.pure.{0, 0, 1}.categorical.reduct collapse).obj M = witness := by
  rintro ⟨M, h⟩
  apply separated
  exact h ▸ (Freyd.pure.categorical.satisfaction collapse M _).mp (identified M)

end Silmaril.SSA.CalculusInstitution.Examples
