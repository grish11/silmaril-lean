module

public import Silmaril.SSA.Isotope.LetParIter.While.Translation.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Sequencing.Thms

/-! # One-step expansions in the native and mixed generated theories -/

@[expose] public section

namespace Silmaril.Isotope.LetParIter.While

open Silmaril.Semantics.While.Syntax

universe u v

variable {A : Type u} {G : Type v} {n : Nat}

/-- Keep the administrative binders of the native fixpoint axiom.
Only the right result runs the residual iteration. -/
def unroll (b : G) (c : Cmd A G) (β : BoundCtx Code n) : Native A G β unit :=
  let d := (nativeStep b (lower c ((β.snoc unit).snoc unit))).2
  ⟨_, .let₁ .unit (.case d (.bv (ι := 0)) (.iter (.bv (ι := 0))
    ((d.rename (LetIter.LocallyNameless.TypedRenaming.underBinder β unit unit)).rename
      (LetIter.LocallyNameless.TypedRenaming.underBinder (.snoc β unit) unit unit))))⟩

/-- The entire mixed body, including any joins, is retained under the new binders. -/
def unrollPar (b : G) (c : PCmd A G) (β : BoundCtx Code n) : Mixed A G β unit :=
  let d := (mixedStep b (lowerPar c ((β.snoc unit).snoc unit))).2
  ⟨_, .let₁ .unit (.case (h := hasCase) d Typing.newest
    (.iter (h := rfl) Typing.newest (Typing.underBinder (Typing.underBinder d))))⟩

end Silmaril.Isotope.LetParIter.While
