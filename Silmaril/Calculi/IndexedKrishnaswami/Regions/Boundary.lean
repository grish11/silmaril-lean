module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Naturality

/-!
# Why the generated function operations need a standard interpretation

An identity equation can be substituted inside a callback in every source
model. An arbitrary first-order model can distinguish the two implementations.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions.Boundary

open Silmaril.MLIR.Institution

abbrev arity : OpArity true := ⟨1, 1, ⟨1, fun _ => ⟨1, 1⟩⟩⟩
abbrev one : Fin 1 → Unit := fun _ => ()
abbrev iface : Profile arity Unit := ⟨one, one, fun _ => one, fun _ => one⟩

inductive Symbol : {a : OpArity true} → Profile a Unit → Type
  | use : Symbol iface

def dialect : Vocabulary := ⟨Unit, Symbol⟩

abbrev Body := Block dialect one one

def identity : Body := fun i => .var i

/-- Use an entire block as the isolated body, passing the ambient input
as the operation's single ordinary operand. -/
def invoke (b : Body) : Body :=
  fun i => .app (S := dialect) Symbol.use identity (fun _ => b) i

def law (b : Body) : Equation dialect := ⟨1, 1, one, one, b, identity⟩

theorem congruence (M : Model dialect) (h : (law (invoke identity)).Holds M) :
    (law (invoke (invoke identity))).Holds M := fun x i =>
  (congrArg (fun (b : Assignment M.carrier one → Assignment M.carrier one) => M.op Symbol.use x (fun _ => b) i)
    (funext fun y => funext fun j => h y j)).trans (h x i)

/-- A legitimate total source interpretation calls the body on a
fresh, negated input. Two nested applications undo one another. -/
def toggle : Model dialect where
  carrier _ := Bool
  op
    | .use, args, bodies => bodies 0 (fun _ => !(args 0))

theorem toggle_twice : (law (invoke (invoke identity))).Holds toggle := by
  intro x i
  rw [Fin.eq_zero i]
  exact Bool.not_not _

/-- A first-order model with Boolean tags instead of function spaces.
A lifted application is always tagged true, a projection false. -/
def tags : Model (target dialect) where
  carrier _ := Bool
  op
    | .proj _ _, _, _ => fun _ => false
    | .lift _ _ _, _, _ => fun _ => true
    | Prim.call Symbol.use _, x, _ => fun _ =>
      xor (x ((order arity).symm (.inl 0))) (x ((order arity).symm (.inr ⟨0, 0⟩)))

theorem tags_once : (equation (law (invoke identity))).Holds tags := by
  intro x i
  rw [Fin.eq_zero i]
  exact Bool.xor_false _

theorem tags_twice : ¬ (equation (law (invoke (invoke identity)))).Holds tags :=
  fun h => Bool.noConfusion (h (fun _ => false) (0 : Fin 1))

/-- Even an arbitrary, non-functorial proposed model reduct cannot
preserve and reflect all data equations for this fixed translation. -/
theorem no_reduct :
    ¬ ∃ ρ : Model (target dialect) → Model dialect,
      ∀ M e, (equation e).Holds M ↔ e.Holds (ρ M) := by
  rintro ⟨ρ, h⟩
  exact tags_twice ((h tags _).mpr (congruence _ ((h tags _).mp tags_once)))

end SSA.Indexed.MLIR.Regions.Boundary
