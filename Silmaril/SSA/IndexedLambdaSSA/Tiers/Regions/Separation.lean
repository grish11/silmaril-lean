module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Structural

/-! # A dead block whose parameter type is invisible in the region code -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.DeadBlock

open Silmaril.Isotope
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic

variable {τ ε : Type} [TypeFormers τ] (P : InstrSig τ ε)

/-- No free inputs and a single unit exit. -/
def index (τ : Type) [TypeFormers τ] : Native.NativeIndex τ := ⟨0, .nil, 1, fun _ => unit⟩

/-- Both the entry and the unused block jump past the internal label. -/
def witness (A : τ) : Endpoint P (index τ) :=
  Binary.cfg (fun _ : Fin 1 => A)
    (Binary.br (1 : Fin 2) ⟨⟨.unit, trivial⟩, .unit⟩)
    (fun _ => Binary.br (1 : Fin 2) ⟨⟨.unit, trivial⟩, .unit⟩)

theorem same_code (A B : τ) : forget (witness P A) = forget (witness P B) := rfl

private def parameters {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {r : LambdaSSA.Region P.Instr} :
    LambdaSSA.Region.Derivation P.Instr L β r → List τ
  | .cfg R _ _ => List.ofFn R
  | _ => []

theorem injective : Function.Injective (witness P) := fun _ _ h =>
  Option.some.inj (congrArg (fun a : Endpoint P (index τ) => (parameters P a.2).head?) h)

theorem forget_not_injective {A B : τ} (h : A ≠ B) :
    ¬ Function.Injective (forget (P := P) (i := index τ)) :=
  fun hf => h (injective P (hf (same_code P A B)))

variable (p : Profile)

/-- Use the same surface syntax for every possible block parameter. -/
def quoted (A : τ) : Side p P (index τ) := (split p P _).quote (witness P A)

theorem same_surface (A B : τ) : (quoted P p A).term = (quoted P p B).term := rfl

theorem sat_initial_iff (A B : τ) :
    ((Structural.indexed p).obj P).Sat (Structural.initial P) (equate (quoted P p A) (quoted P p B)) ↔ A = B :=
  (Structural.sat_initial p _ _).trans (injective P).eq_iff

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.DeadBlock
