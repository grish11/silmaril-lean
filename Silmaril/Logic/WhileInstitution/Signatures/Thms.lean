module

public import Silmaril.Logic.WhileInstitution.Signatures.Defs
public import Silmaril.Logic.WhileInstitution.Programs.Thms
import Silmaril.Proofs.Logic.WhileInstitution.Signatures.Injectivity

/-! # Renaming and injectivity in the WHILE comparison institutions -/

public section

namespace Silmaril.Logic.WhileInstitution.Signatures

open CategoryTheory Silmaril.Semantics.While Silmaril.Semantics.While.Syntax

universe u v i w x

variable {Sign : Type u} [Category.{v} Sign]
  (I : Sign ⥤ Type i) (V : Type w) (X : Sign ⥤ Type x)
  {S T : Sign} (σ : S ⟶ T)

theorem programs_map (p : Program (I.obj S) V (X.obj S)) :
    (programs I V X).map σ p =
      p.map (Atom.map (I.map σ) (X.map σ)) (BExpr.map (I.map σ)) := rfl

theorem parallelPrograms_map (p : PProgram (I.obj S) V (X.obj S)) :
    (parallelPrograms I V X).map σ p =
      p.map (Atom.map (I.map σ) (X.map σ)) (BExpr.map (I.map σ)) := rfl

@[simp] theorem fixed_guard {ι : Type i} (b : BExpr ι V) :
    (guards (fixed Sign ι) V).map σ b = b :=
  BExpr.map_id b

@[simp] theorem fixed_assign {ι : Type i} (y : ι) (e : VExpr ι V) :
    (atoms (fixed Sign ι) V X).map σ (.assign y e) = .assign y e :=
  congrArg (Atom.assign y) (VExpr.map_id e)

@[simp] theorem map_extra (a : X.obj S) :
    (atoms I V X).map σ (.extra a) = .extra (X.map σ a) := rfl

/-- Assignment and extension leaves detect collisions of either alphabet map. -/
theorem atoms_map_injective_iff :
    Function.Injective ((atoms I V X).map σ) ↔
      Function.Injective (I.map σ) ∧ Function.Injective (X.map σ) :=
  Proofs.Logic.WhileInstitution.Signatures.atoms_map_injective_iff I V X σ

/-- Characterize preservation of distinct sequential syntax trees. -/
theorem programs_map_injective_iff :
    Function.Injective ((programs I V X).map σ) ↔
      Function.Injective (I.map σ) ∧ Function.Injective (X.map σ) :=
  ⟨fun h => (atoms_map_injective_iff I V X σ).mp
      fun _ _ e => Cmd.atom.inj (h (congrArg Cmd.atom e)),
    fun h => Cmd.map_injective (Atom.map_injective h.1 h.2) (BExpr.map_injective h.1)⟩

/-- The same criterion holds with arbitrary nesting of parallel commands. -/
theorem parallelPrograms_map_injective_iff :
    Function.Injective ((parallelPrograms I V X).map σ) ↔
      Function.Injective (I.map σ) ∧ Function.Injective (X.map σ) :=
  ⟨fun h => (atoms_map_injective_iff I V X σ).mp
      fun _ _ e => PCmd.atom.inj (h (congrArg PCmd.atom e)),
    fun h => PCmd.map_injective (Atom.map_injective h.1 h.2) (BExpr.map_injective h.1)⟩

end Silmaril.Logic.WhileInstitution.Signatures
