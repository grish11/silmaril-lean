module

public import Silmaril.SSA.LocalOutcomes.Thms
public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms

/-!
# Primitive independence and infinite runs

A new countermodel for Neel Krishnaswami's sequential λ_lab, theory §8.2.
See [the pinned source and attribution](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section

namespace SSA.PrimitiveExchange

open Nom Ref

/-- Addition gives a total, cancellative separation algebra. The state
contains no names. Nonpositive balances admit unbounded iteration. -/
structure State where
  balance : Int
  deriving DecidableEq

instance : NomSepAlg ℕ State where
  toNominal := Nominal.discrete ℕ State
  Join a b c := a.balance + b.balance = c.balance
  emp := ⟨0⟩
  join_comm h := by omega
  join_assoc {a b c _ _} h h' := ⟨⟨b.balance + c.balance⟩, rfl, by dsimp; omega⟩
  join_emp _ := Int.add_zero _
  join_func {a b x y} h h' := by cases x; cases y; congr 1; dsimp at *; omega
  join_cancel {x y _ _} h h' := by cases x; cases y; congr 1; dsimp at *; omega
  join_smul _ _ _ _ h := h

inductive Cmd | tick | seal
  deriving DecidableEq

abbrev Bit := Sum PUnit.{1} PUnit.{1}
abbrev stop : Bit := .inl .unit
abbrev again : Bit := .inr .unit

/-- Stopping is always possible. Continuing consumes one unit of a positive
balance and must leave at least one. Sealing chooses any positive balance
on the first call and preserves an already positive balance. -/
def edge : Cmd → Bit → Int → Int → Prop
  | .tick, .inl _, w, v => v = w
  | .tick, .inr _, w, v => (w ≤ 0 ∧ v = w) ∨ (1 < w ∧ v = w - 1)
  | .seal, .inl _, w, v => (w ≤ 0 ∧ 0 < v) ∨ (0 < w ∧ v = w)
  | .seal, .inr _, _, _ => False

inductive BaseType | loc | val
inductive Op | cmd (c : Cmd) | ch | read | write | free | alloc
  deriving DecidableEq

/-- The heap part of this abstract signature has a singleton value type.
Locations are names. A points-to assertion denotes the unit resource. -/
@[reducible] def sig : Sig where
  Base := BaseType
  POp := Empty
  psrc := Empty.elim
  ptrg := Empty.elim
  EOp := Op
  esrc
    | .cmd _ | .ch => .unit
    | .read | .free => .base .loc
    | .write => .prod (.base .loc) (.base .val)
    | .alloc => .base .val
  etrg
    | .cmd _ | .ch => .sum .unit .unit
    | .read => .base .val
    | .write | .free => .unit
    | .alloc => .base .loc

@[reducible] def base : BaseType → Type
  | .loc => ℕ
  | .val => PUnit

@[reducible] instance baseNom (b : BaseType) : Nominal ℕ (base b) :=
  match b with
  | .loc => inferInstanceAs (Nominal ℕ ℕ)
  | .val => Nominal.discrete ℕ PUnit

noncomputable section
abbrev actions := actSigOf sig base

/-- Outcomes of the two extra commands. Neither creates a name. -/
def outcomes (c : Cmd) (w : State) : Set (Res ℕ (Bit × State)) :=
  {o | ∃ x n, edge c x w.balance n ∧ o = Res.mk ∅ (x, State.mk n)}

/-- The other primitives are scheduler choice, fresh allocation, and
heap operations with trivial payload and footprint. -/
def steps : (k : Op) → State → Set (Res ℕ (TyDen base (sig.etrg k) × State))
  | .cmd c, w => outcomes c w
  | .ch, w => {o | o = Res.mk ∅ (stop, w) ∨ o = Res.mk ∅ (again, w)}
  | .read, w | .write, w | .free, w => {Res.mk ∅ (PUnit.unit, w)}
  | .alloc, w => newSet w

def machine : Machine ℕ actions State where
  step a w := some (steps a.kind w)

def scheduler : machine.Sched where
  ch := ⟨Op.ch, PUnit.unit⟩
  l := stop
  r := again
  ne := by intro h; cases h
  fix_ch := fun _ => rfl
  fix_res := fun _ x => by cases x <;> rfl
  step_eq := fun _ => rfl

@[reducible] def model : Model ℕ sig State where
  base := base
  pop p := nomatch p
  pop_smul p := nomatch p
  mach := machine
  sched := scheduler
  loc := .loc
  ofName a := a
  ofName_smul := fun _ _ => rfl

/-- Commands own an arbitrary balance. Heap specifications use the unit
resource; the read ghost and returned value both have singleton type. -/
def footprint : Op → Set State
  | .cmd _ | .ch => Set.univ
  | _ => {SepAlg.emp}

def spec (k : Op) : Spec model k where
  G := match k with | .read => .base .val | _ => .unit
  pre _ _ := footprint k
  post _ _ _ := footprint k
  pre_smul := fun _ _ _ _ h => h
  post_smul := fun _ _ _ _ _ h => h

def specs : Specs model where
  sp := spec
  fresh k := k = Op.alloc
  ax _ _ _ _ := False

/-- A real primitive in the extended machine, with its typed argument. -/
abbrev inst (k : Op) (a : model.ty (sig.esrc k)) : model.sig.Act := ⟨.inl k, a⟩

/-- An action followed by its identity exit. -/
def runCmd (c : Cmd) : RTm model [] (.arr (.sum .unit .unit)) .reg :=
  .op (Op.cmd c) .unit (.exit (.var .z))

end
end SSA.PrimitiveExchange
