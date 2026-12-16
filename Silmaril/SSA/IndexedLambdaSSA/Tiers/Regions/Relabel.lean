module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.Relabel

/-! # Instruction maps on entire region derivations -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions

open CategoryTheory Silmaril.Isotope
open Isotope.Institution (InstrSig)

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}
  {n k : Nat} {β : BoundCtx τ n} {L : Fin k → τ} {A : τ}

@[simp] theorem Argument.map_id (x : Argument P β A) : x.map (𝟙 P) = x :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.arg_id x

theorem Argument.map_comp (f : P ⟶ Q) (g : Q ⟶ S) (x : Argument P β A) :
    x.map (f ≫ g) = (x.map f).map g :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.arg_comp f g x

theorem Argument.map_code (g : P ⟶ Q) (x : Argument P β A) :
    (x.map g).1.val = x.1.val.mapInstr g.instr :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.arg_code g x

@[simp] theorem Binary.map_id (a : Binary P β L) : a.map (𝟙 P) = a :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.map_id a

theorem Binary.map_comp (f : P ⟶ Q) (g : Q ⟶ S) (a : Binary P β L) :
    a.map (f ≫ g) = (a.map f).map g :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.map_comp f g a

/-- Forgetting all intermediate types gives ordinary structural relabelling. -/
theorem Binary.map_code (g : P ⟶ Q) (a : Binary P β L) :
    (a.map g).1 = a.1.mapInstr g.instr :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Regions.map_code g a

end Silmaril.SSA.IndexedLambdaSSA.Tiers.Regions
