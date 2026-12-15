module

public import Mathlib.CategoryTheory.Functor.Const
public import Silmaril.Logic.WhileInstitution.Programs.Defs
public import Silmaril.Semantics.While.Expressions.Thms

/-! # Alphabets for WHILE comparisons

A signature determines its identifiers through `I` and its extra command
leaves through `X`. The value type and the function payloads in expressions
stay fixed. Both functors see the same signature morphism.
-/

@[expose] public section

namespace Silmaril.Logic.WhileInstitution.Signatures

open CategoryTheory Silmaril.Semantics.While

universe u v i w x

variable {Sign : Type u} [Category.{v} Sign]

/-- Use a single identifier type with identity renaming at every signature. -/
abbrev fixed (Sign : Type u) [Category.{v} Sign] (ι : Type i) : Sign ⥤ Type i :=
  (Functor.const Sign).obj ι

variable (I : Sign ⥤ Type i) (V : Type w) (X : Sign ⥤ Type x)

/-- Value expressions can themselves serve as operands of extension commands. -/
def values : Sign ⥤ Type (max i w) where
  obj S := VExpr (I.obj S) V
  map σ := TypeCat.ofHom (VExpr.map (I.map σ))
  map_id S := by
    rw [I.map_id]
    exact congrArg TypeCat.ofHom (funext VExpr.map_id)
  map_comp σ τ := by
    rw [I.map_comp]
    exact congrArg TypeCat.ofHom (funext fun e => (VExpr.map_comp (I.map σ) (I.map τ) e).symm)

/-- Guards rename the variables in their value expressions. -/
def guards : Sign ⥤ Type (max i w) where
  obj S := BExpr (I.obj S) V
  map σ := TypeCat.ofHom (BExpr.map (I.map σ))
  map_id S := by
    rw [I.map_id]
    exact congrArg TypeCat.ofHom (funext BExpr.map_id)
  map_comp σ τ := by
    rw [I.map_comp]
    exact congrArg TypeCat.ofHom (funext fun b => (BExpr.map_comp (I.map σ) (I.map τ) b).symm)

/-- Assignments use `I` for targets and reads. Extension leaves use `X`. -/
def atoms : Sign ⥤ Type (max i w x) where
  obj S := Atom (I.obj S) V (X.obj S)
  map σ := TypeCat.ofHom (Atom.map (I.map σ) (X.map σ))
  map_id S := by
    rw [I.map_id, X.map_id]
    exact congrArg TypeCat.ofHom (funext Atom.map_id)
  map_comp σ τ := by
    rw [I.map_comp, X.map_comp]
    exact congrArg TypeCat.ofHom (funext fun a =>
      (Atom.map_comp (I.map σ) (X.map σ) (I.map τ) (X.map τ) a).symm)

/-- Sequential syntax for `inst (programs I V X) O`. -/
abbrev programs := seqPrograms (atoms I V X) (guards I V)

/-- Parallel syntax for `inst (parallelPrograms I V X) O`. -/
abbrev parallelPrograms := parPrograms (atoms I V X) (guards I V)

end Silmaril.Logic.WhileInstitution.Signatures
