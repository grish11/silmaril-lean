module

public import Silmaril.SSA.AssertionFlowcharts.Defs

/-!
# A data-free signature for Neel Krishnaswami's C3

The programs use one unit action. The second symbol is required by the
pinned model's scheduler. There are no pure instruction symbols.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.UnitAction

open _root_.SSA Ref Nom SepAlg AssertionCompleteness

inductive Symbol
  | tick | choose

abbrev sig : Sig :=
  { Std.sig with
    POp := Empty, psrc := Empty.elim, ptrg := Empty.elim
    EOp := Symbol, esrc := fun _ => .unit
    etrg := fun f => match f with | .tick => .unit | .choose => .sum .unit .unit }

abbrev Exit : sig.LTy := .arr .unit

def skip {Γ : Ctx sig} : Reg sig Γ Exit := .app .stoup .unit

def tick {Γ : Ctx sig} : Reg sig Γ Exit := .op .tick .unit skip

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]

/-- The specification owns nothing before or after the action.
The ghost parameter is unit. There are no region axioms. -/
def specs (I : Model N sig W) : Specs I where
  sp _ :=
    { G := .unit
      pre := fun _ _ => {emp}
      post := fun _ _ _ => {emp}
      pre_smul := fun π _ _ _ h => by obtain rfl := h; exact NomSepAlg.smul_emp π
      post_smul := fun π _ _ _ _ h => by obtain rfl := h; exact NomSepAlg.smul_emp π }
  fresh _ := False
  ax := fun _ _ _ _ => False

/-- The class of all interpretations satisfying the soundness hypotheses
for the indicated specifications. No equation between programs is a field. -/
structure World extends Interpretation sig where
  equivariant : model.mach.Equivariant
  noInvent : model.mach.NoInvent
  w1 : NomSepAlg.W1 Names State
  w2 : NomSepAlg.W2 Names State
  valid : ∀ f, ((specs model).sp f).Valid False

/-- Trivial preconditions and exit assertions suffice. -/
def language : Language World.toInterpretation where
  Pre _ := Unit
  Post _ _ := Unit
  pre _ _ _ := .top
  post w Γ l _ := (Pointers.unrestricted w.model Γ l).set .one

/-- An effect algebra recording only the conjunction of the three
predicates. The scheduler and ghost commands carry no guarantees. -/
def effects (I : Model N sig W) (ro : I.ReadOnly .tick) (det : I.Deterministic .tick) : EffAlg I where
  E _ := Bool
  one := true
  seq := Bool.and
  join := Bool.and
  star := id
  act f _ := match f with | .tick => true | .choose => false
  inhale := false
  exhale := false
  observe := false
  new := false
  par := false
  wk := id
  le _ x y := x = y
  pred _ b := if b then True else False
  pred_seq _ x y := by cases x <;> cases y <;> simp
  pred_join _ x y := by cases x <;> cases y <;> simp
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ h := by subst_vars; exact id
  ro_act f _ h := by cases f; exact ro; exact h.elim
  det_act f _ h := by cases f; exact det; exact h.elim
  not_inhale _ := id
  not_ro_exhale := id
  not_ro_new := id
  not_par _ := id

/-- A concrete member uses the port's standard heaps and scheduler
outcomes. Tick takes one actual machine step. -/
noncomputable def machine : Machine ℕ (actSigOf sig (Std.base ℕ)) (Heap ℕ) where
  step
    | ⟨.tick, _⟩, w => some {Res.mk ∅ (PUnit.unit, w)}
    | ⟨.choose, _⟩, w => Std.step .ch .unit w

noncomputable abbrev heapModel : Model ℕ sig (Heap ℕ) where
  base := Std.base ℕ
  pop := fun p => p.elim
  pop_smul := fun p => p.elim
  mach := machine
  sched :=
    { ch := ⟨.choose, .unit⟩
      l := .inl .unit
      r := .inr .unit
      ne := Sum.inl_ne_inr
      fix_ch := fun _ => rfl
      fix_res := fun _ b => by cases b <;> rfl
      step_eq := fun _ => rfl }
  loc := .loc
  ofName := id
  ofName_smul := fun _ _ => rfl

end Silmaril.SSA.AssertionFlowcharts.UnitAction
