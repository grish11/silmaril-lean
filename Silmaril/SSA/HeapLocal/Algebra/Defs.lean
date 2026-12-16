module

public import Silmaril.SSA.HeapLocal.Kleisli.Thms
public import Mathlib.CategoryTheory.Monad.Limits

/-!
# Algebras of Neel Krishnaswami's local heap monad

New formalization of the question in *A commutative state monad over heaps*,
`notes/heap-monad.md` §6. The algebras, homomorphisms and free/forgetful
adjunction are Mathlib's Eilenberg–Moore constructions.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory
variable (A H : Type) [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] (b : Bool)

abbrev Alg := (monadOver A H b).Algebra

noncomputable abbrev free := (monadOver A H b).free
noncomputable abbrev forget := (monadOver A H b).forget
noncomputable abbrev adjunction : free A H b ⊣ forget A H b := (monadOver A H b).adj

variable {A H b} {X Y Z : Alg A H b} {U V : Family A H}

abbrev act (X : Alg A H b) : Hom (T b X.A) X.A := X.a

abbrev underlying (f : X ⟶ Y) : Hom X.A Y.A := f.f

theorem action_unit (X : Alg A H b) : (HeapLocal.unit b X.A).comp (act X) = Hom.id X.A := X.unit

theorem action_assoc (X : Alg A H b) :
    (extend (Hom.id (T b X.A))).comp (act X) = (map b (act X)).comp (act X) := X.assoc

theorem action_map (f : X ⟶ Y) :
    (map b (underlying f)).comp (act Y) = (act X).comp (underlying f) := f.h

noncomputable abbrev Free (b : Bool) (U : Family A H) : Alg A H b := (free A H b).obj U

noncomputable def fold (f : Hom U X.A) : Free b U ⟶ X :=
  ((adjunction A H b).homEquiv U X).symm f

theorem fold_arrow (f : Hom U X.A) : underlying (fold (X := X) f) = (map b f).comp (act X) := by
  unfold fold adjunction
  rw [Adjunction.homEquiv_counit, CategoryTheory.Monad.adj_counit]; rfl

theorem unit_fold (f : Hom U X.A) :
    (HeapLocal.unit b U).comp (underlying (fold (X := X) f)) = f :=
  ((adjunction A H b).homEquiv U X).apply_symm_apply f

theorem fold_unique (f : Free b U ⟶ X) :
    fold ((HeapLocal.unit b U).comp (underlying f)) = f :=
  ((adjunction A H b).homEquiv U X).symm_apply_apply f

variable {D E : Family A H}

omit [DecidableEq A] [Infinite A] [Store A H] in
theorem app_eq {f g : Hom U V} (h : f = g) (x : U) : f x = g x := congrArg (fun j : Hom U V => j x) h

omit [DecidableEq A] [Infinite A] [Store A H] in
@[simp] theorem apply_comp (f : Hom U V) (g : Hom V D) (x : U) : f.comp g x = g (f x) := rfl

omit [DecidableEq A] [Infinite A] [Store A H] in
theorem comp_assoc (f : Hom U V) (g : Hom V D) (h : Hom D E) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

theorem map_comp (f : Hom U V) (g : Hom V D) : map b (f.comp g) = (map b f).comp (map b g) :=
  (monadOver A H b).map_comp f g

theorem hom_ext {f g : X ⟶ Y} (h : underlying f = underlying g) : f = g :=
  CategoryTheory.Monad.Algebra.Hom.ext h

theorem underlying_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    underlying (f ≫ g) = (underlying f).comp (underlying g) := rfl

end Silmaril.SSA.HeapLocal.Algebra
