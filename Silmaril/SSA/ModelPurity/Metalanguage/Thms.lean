module

public import Silmaril.SSA.ModelPurity.Metalanguage.Defs
import Silmaril.Proofs.SSA.ModelPurity.Metalanguage.Sound

/-!
# Soundness for Moggi's do-notation with sums

This proves the metalanguage assertion of Neel Krishnaswami's *SSA v2*,
`notes/proofs.md` §§0.4 and 10(3), for the first-order language in `Defs`.
-/

public section

universe u v

namespace Silmaril.SSA.ModelPurity.Metalanguage

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {T : StrongMonad V} {S : Sig} (I : Interp S T)
variable {Γ Δ A B : Ty S.Base} {H : Equations S}

namespace Interp

/-- Substitution below a binder is the product with the identity. -/
theorem eval_keep (u : Tm S Γ Δ) (A : Ty S.Base) :
    I.eval (u.keep A) = I.eval u ▷ I.obj A :=
  Proofs.SSA.ModelPurity.Metalanguage.eval_keep I u A

/-- Changing only the last variable acts on the right factor of the product. -/
theorem eval_mapLast (Γ : Ty S.Base) (v : Tm S A B) :
    I.eval (v.mapLast Γ) = I.obj Γ ◁ I.eval v :=
  Proofs.SSA.ModelPurity.Metalanguage.eval_mapLast I Γ v

/-- Any interpretation satisfying the generating equations satisfies every derivation. -/
theorem sound_of_validates (h : I.Validates H) {f g : Tm S Γ A} (d : Derives H f g) :
    I.eval f = I.eval g :=
  Proofs.SSA.ModelPurity.Metalanguage.sound I h d

/-- The first-order computational metalanguage with finite sums is sound for
every strong monad on a cartesian distributive base. -/
theorem sound {f g : Tm S Γ A} (d : Eqv f g) : I.eval f = I.eval g :=
  I.sound_of_validates (fun h => False.elim h) d

end Interp

end Silmaril.SSA.ModelPurity.Metalanguage
