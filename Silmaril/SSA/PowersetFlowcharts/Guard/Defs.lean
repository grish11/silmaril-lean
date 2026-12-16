module

public import Silmaril.SSA.PowersetComparison.UnitAction.Thms
public import Silmaril.SSA.AssertionPowerset.HeapRules.Thms
public import Silmaril.SSA.PowersetFrame.Thms

/-! # Model-dependent input predicates in C3

Neel Krishnaswami, *ssa-v2*, lab-assertions-powerset §§1.1, 6.2–3
and 7.4. See NOTICES/KrishnaswamiSSA. Extend the four built-in
instructions by a single unit instruction. No additional axioms
or independence pairs involving that instruction are required.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetFlowcharts.Guard

open _root_.SSA SSA.SepAlg AssertionPowerset

variable {H : Type} [SepAlg H]

/-- At the empty part, does some ghost guarantee the empty part
on return? This is an assertion built from ∃, emp, ∧ and wand. -/
def entry (K : Contract H Unit) : Set H :=
  {emp} ∩ ⋃ i, K.pre i ∩ wand (K.post i ()) {emp}

/-- One specification with a sort interpreted by an arbitrary set. -/
def keep (G : Type) : Contract H Unit :=
  ⟨G, fun _ => {emp}, fun _ _ => {emp}⟩

variable (D : HeapTheory.Data)

/-- The additional instruction has no parameters other than unit. -/
abbrev sig : Sig where
  Base := D.Base
  POp := D.POp
  psrc := D.src
  ptrg := D.trg
  EOp := Option HeapTheory.Kind
  esrc
    | some k => D.sig.esrc k
    | none => .unit
  etrg
    | some k => D.sig.etrg k
    | none => .unit

def once : Reg (sig D) [] (.arr .unit) := .op none .unit (.app .stoup .unit)
def twice : Reg (sig D) [] (.arr .unit) := .op none .unit (.op none .unit (.app .stoup .unit))

variable [DecidableEq D.Loc]

/-- Allow the entire specification of the unit instruction to vary. -/
@[reducible] noncomputable def spec (K : Contract D.State Unit) (c : Beh D.State Unit) :
    Spec D.State (sig D) where
  impl.base := D.base
  impl.pop := D.pop
  impl.eop
    | some k => D.spec.impl.eop k
    | none => fun _ => c
  contract
    | some k => D.spec.contract k
    | none => fun _ => K

/-- The test of derivability changes just one action. It adds the
given cell if vacant and otherwise gives no return. -/
noncomputable def insertCell (K : Contract D.State Unit) (c : Beh D.State Unit)
    (l : D.Loc) (v : D.Val) : PowersetComparison.Actions (spec D K c)
  | some k => D.spec.impl.eop k
  | none => fun _ => Ghost.inhale {Heap.cell l v}

end Silmaril.SSA.PowersetFlowcharts.Guard
